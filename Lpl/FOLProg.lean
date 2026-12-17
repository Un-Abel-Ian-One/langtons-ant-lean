import Lpl.FOLComplete
import Lpl.CmdAnt

/-!
# The first-order checker as a register program

`encCheckFor φ` of `Lpl/FOLEncoding.lean`, written in the register language of `Lpl/RegProg.lean`
(two registers, a guard, commands that read one field at an address computed from the registers).
As in `Lpl/EncProg.lean`, every check compares a field with a register or a constant after a few
pointer lookups, re-deriving pointers from fields at fixed addresses when both registers are taken.

The renaming of a variable needs four numbers (the variable `v`, the depth `k`, the mode and `y`),
more than two registers. It is checked in four guarded cases instead (`renVar_iff`): `v < k`;
`v ≥ k` in mode 0; `v > k` in mode 1; `v = k` in mode 1. Each compares the renamed variable with
the registers, so the registers only ever hold fields.

**`encCmds_block`**: the program succeeds exactly when `encCheckFor φ` holds.
-/

set_option linter.unusedSimpArgs false

namespace Ant

namespace RegProg

/-- Set the guard from a field and the registers. -/
def guardR (addr : ℕ → ℕ → ℕ) (k : ℕ) (p : ℕ → Regs → Bool) : Cmd :=
  ⟨addr, k, fun v R => some { R with g := p v R }⟩

/-- Narrow the guard by a field and the registers. -/
def andG (addr : ℕ → ℕ → ℕ) (k : ℕ) (p : ℕ → Regs → Bool) : Cmd :=
  ⟨addr, k, fun v R => some { R with g := R.g && p v R }⟩

variable (x : ℕ → Bool)

@[simp] theorem execAll_guardR (addr : ℕ → ℕ → ℕ) (k : ℕ) (p : ℕ → Regs → Bool) (cs : List Cmd)
    (R : Regs) :
    execAll x (guardR addr k p :: cs) R =
      execAll x cs { R with g := p (fld x (addr R.r0 R.r1) k) R } := rfl

@[simp] theorem execAll_andG (addr : ℕ → ℕ → ℕ) (k : ℕ) (p : ℕ → Regs → Bool) (cs : List Cmd)
    (R : Regs) :
    execAll x (andG addr k p :: cs) R =
      execAll x cs { R with g := R.g && p (fld x (addr R.r0 R.r1) k) R } := rfl

variable {V : ℕ}

theorem cmdOK_guardR (addr : ℕ → ℕ → ℕ) (k : ℕ) (p : ℕ → Regs → Bool) (hk : 2 ^ k ≤ V) :
    CmdOK V (guardR addr k p) := by
  refine ⟨hk, fun v _ R R' hR h => ?_⟩
  simp only [guardR, Option.some.injEq] at h
  subst h; exact hR

theorem cmdOK_andG (addr : ℕ → ℕ → ℕ) (k : ℕ) (p : ℕ → Regs → Bool) (hk : 2 ^ k ≤ V) :
    CmdOK V (andG addr k p) := by
  refine ⟨hk, fun v _ R R' hR h => ?_⟩
  simp only [andG, Option.some.injEq] at h
  subst h; exact hR

end RegProg

namespace FOL

/-- **The renaming of a variable, in cases.** -/
theorem renVar_cases (m y k v : ℕ) :
    renVar m y k v =
      if v < k then v else if m = 1 then (if v = k then y + k else v - 1) else v + 1 := by
  unfold renVar rho
  by_cases h : v < k
  · simp [h]
  · simp only [h, ↓reduceIte]
    by_cases hm : m = 1
    · simp only [hm, ↓reduceIte]
      by_cases hv : v = k
      · subst hv; simp [inst]
      · obtain ⟨j, hj⟩ : ∃ j, v - k = j + 1 := ⟨v - k - 1, by omega⟩
        rw [hj]; simp only [inst, hv, ↓reduceIte]; omega
    · simp only [hm, ↓reduceIte, Nat.succ_eq_add_one]; omega

/-- The four cases the program checks. -/
theorem renVar_iff (m y k v z : ℕ) :
    z = renVar m y k v ↔
      (v < k → z = v) ∧ (¬ v < k → m ≠ 1 → z = v + 1) ∧ (k < v → m = 1 → z = v - 1) ∧
        (v = k → m = 1 → z = y + v) := by
  rw [renVar_cases]
  split_ifs <;> omega

theorem blt_eq_false (a b : ℕ) : Nat.blt a b = false ↔ ¬ a < b := by
  rw [← Nat.blt_eq]; cases Nat.blt a b <;> simp

namespace FDims

open RegProg

variable (d : FDims) (x : ℕ → Bool)

/-! ## Addresses -/

/-- Register 0 (`false`) or 1. -/
def sel (r : Bool) (r0 r1 : ℕ) : ℕ := if r then r1 else r0

def kindR (r : Bool) : ℕ → ℕ → ℕ := fun r0 r1 => sel r r0 r1 * d.nodeSize
def leftR (r : Bool) : ℕ → ℕ → ℕ := fun r0 r1 => sel r r0 r1 * d.nodeSize + 3
def rightR (r : Bool) : ℕ → ℕ → ℕ := fun r0 r1 => sel r r0 r1 * d.nodeSize + 3 + d.w
/-- A child: left (`false`) or right. -/
def dirR (dir r : Bool) : ℕ → ℕ → ℕ := if dir then d.rightR r else d.leftR r

/-- The start of claim `c`, and of the claim in a register. -/
def cS (c : ℕ) : ℕ := d.claimBase + c * d.claimSize
def cSR (r : Bool) (r0 r1 : ℕ) : ℕ := d.claimBase + sel r r0 r1 * d.claimSize

/-- The start of line `ℓ`, and of the line in a register. -/
def lA (ℓ : ℕ) : ℕ := d.lineBase + ℓ * d.lineSize
def lAR (r : Bool) (r0 r1 : ℕ) : ℕ := d.lineBase + sel r r0 r1 * d.lineSize

/-- A constant address. -/
def cst (a : ℕ) : ℕ → ℕ → ℕ := fun _ _ => a

/-! ## The table -/

/-- Node `n` is well formed. -/
def tableCmds (n : ℕ) : List Cmd :=
  [setG true,
   checkC ((fun _ _ => n * d.nodeSize)) 3 (fun v _ => decide (v ≤ 5)),
   guardC ((fun _ _ => n * d.nodeSize)) 3 (fun v => v != 5),
   checkC ((fun _ _ => n * d.nodeSize + 3 + d.w)) d.w (fun v _ => decide (v < n)),
   guardC ((fun _ _ => n * d.nodeSize)) 3 (fun v => v == 1 || v == 2 || v == 3),
   checkC ((fun _ _ => n * d.nodeSize + 3)) d.w (fun v _ => decide (v < n))]

theorem tableCmds_block (n : ℕ) : Block x (d.tableCmds n) (d.nodeOK x n = true) := by
  intro R
  simp only [tableCmds, execAll_setG, execAll_guard, execAll_check, execAll_nil, cst]
  simp only [nodeOK, kind, left, right]
  have hk := fld_lt x (n * d.nodeSize) 3
  have : fld x (n * d.nodeSize) 3 = 0 ∨ fld x (n * d.nodeSize) 3 = 1 ∨
      fld x (n * d.nodeSize) 3 = 2 ∨ fld x (n * d.nodeSize) 3 = 3 ∨
      fld x (n * d.nodeSize) 3 = 4 ∨ fld x (n * d.nodeSize) 3 = 5 ∨
      fld x (n * d.nodeSize) 3 = 6 ∨ fld x (n * d.nodeSize) 3 = 7 := by
    norm_num at hk; omega
  by_cases h1 : fld x (n * d.nodeSize + 3) d.w < n <;>
    by_cases h2 : fld x (n * d.nodeSize + 3 + d.w) d.w < n <;>
    rcases this with h | h | h | h | h | h | h | h <;> simp [h, h1, h2]

/-! ## The claims -/

/-- `sub`, as a proposition. -/
def subP (c e p q k : ℕ) : Prop :=
  e < c ∧ d.cA x e = p ∧ d.cB x e = q ∧ d.cK x e = k ∧ d.cM x e = d.cM x c ∧ d.cY x e = d.cY x c

theorem sub_iff (c e p q k : ℕ) : d.sub x c e p q k = true ↔ d.subP x c e p q k := by
  simp [sub, subP, and_assoc]

/-- Claim `c`'s nodes are in the table and of the same kind. -/
def claimHead (c : ℕ) : List Cmd :=
  [setG true,
   checkC ((fun _ _ => d.cS c)) d.w (fun v _ => Nat.blt v d.M),
   checkC ((fun _ _ => d.cS c + d.w)) d.w (fun v _ => Nat.blt v d.M),
   loadC false ((fun _ _ => d.cS c)) d.w,
   loadC false (d.kindR false) 3,
   loadC true ((fun _ _ => d.cS c + d.w)) d.w,
   checkC (d.kindR true) 3 (fun v R => v == R.r0)]

/-- Under the guard: the claim at `eAddr` is earlier than `c`, about the children (`dir`) of
claim `c`'s nodes, at depth `k + dk`, with `c`'s mode and `y`. -/
def subC (c eAddr : ℕ) (dir : Bool) (dk : ℕ) : List Cmd :=
  [checkC ((fun _ _ => eAddr)) d.w (fun v _ => Nat.blt v c),
   loadC false ((fun _ _ => eAddr)) d.w,
   loadC true ((fun _ _ => d.cS c)) d.w,
   loadC true (d.dirR dir true) d.w,
   checkC (d.cSR false) d.w (fun v R => v == R.r1),
   loadC true ((fun _ _ => d.cS c + d.w)) d.w,
   loadC true (d.dirR dir true) d.w,
   checkC (fun r0 r1 => d.cSR false r0 r1 + d.w) d.w (fun v R => v == R.r1),
   loadC true ((fun _ _ => d.cS c + 2 * d.w)) d.w,
   checkC (fun r0 r1 => d.cSR false r0 r1 + 2 * d.w) d.w (fun v R => v == R.r1 + dk),
   loadC true ((fun _ _ => d.cS c + 3 * d.w)) 1,
   checkC (fun r0 r1 => d.cSR false r0 r1 + 3 * d.w) 1 (fun v R => v == R.r1),
   loadC true ((fun _ _ => d.cS c + 3 * d.w + 1)) d.w,
   checkC (fun r0 r1 => d.cSR false r0 r1 + 3 * d.w + 1) d.w (fun v R => v == R.r1)]

/-- Set the guard to "claim `c`'s first node has kind `t`". -/
def kindG (c t : ℕ) : List Cmd :=
  [loadC false ((fun _ _ => d.cS c)) d.w, guardC (d.kindR false) 3 (· == t)]

def c1A (c : ℕ) : ℕ := d.cS c + 4 * d.w + 1
def c2A (c : ℕ) : ℕ := d.cS c + 5 * d.w + 1

/-- Under "kind `t`", the checks of `claimOK` for that kind. -/
def atomC (c : ℕ) : List Cmd :=
  d.kindG c 0 ++
    [loadC false ((fun _ _ => d.cS c)) d.w, loadC false (d.leftR false) d.w,
     loadC true ((fun _ _ => d.cS c + d.w)) d.w, checkC (d.leftR true) d.w (fun v R => v == R.r0)]
         ++
    d.subC c (d.c1A c) true 0

def negC (c : ℕ) : List Cmd := d.kindG c 1 ++ d.subC c (d.c1A c) false 0

def impC (c : ℕ) : List Cmd :=
  d.kindG c 2 ++ d.subC c (d.c1A c) false 0 ++ d.subC c (d.c2A c) true 0

def allC (c : ℕ) : List Cmd := d.kindG c 3 ++ d.subC c (d.c1A c) false 1

/-- One case of the renaming of a list cell's variable `v` (in register 0): under "kind 4", the
depth `k` and the mode `m` with `pk v k` and `pm m`, the renamed variable `z` has `pz z v`. -/
def passC (c : ℕ) (pk : ℕ → ℕ → Bool) (pm : ℕ → Bool) (pz : ℕ → ℕ → Bool) : List Cmd :=
  d.kindG c 4 ++
    [loadC false (d.leftR false) d.w,
     andG ((fun _ _ => d.cS c + 2 * d.w)) d.w (fun v R => pk R.r0 v),
     andG ((fun _ _ => d.cS c + 3 * d.w)) 1 (fun v _ => pm v),
     loadC true ((fun _ _ => d.cS c + d.w)) d.w,
     checkC (d.leftR true) d.w (fun v R => pz v R.r0)]

/-- The case `v = k`, mode 1: `z = y + v`. -/
def passY (c : ℕ) : List Cmd :=
  d.kindG c 4 ++
    [loadC false (d.leftR false) d.w,
     andG ((fun _ _ => d.cS c + 2 * d.w)) d.w (fun v R => R.r0 == v),
     andG ((fun _ _ => d.cS c + 3 * d.w)) 1 (fun v _ => v == 1),
     loadC true ((fun _ _ => d.cS c + d.w)) d.w,
     loadC true (d.leftR true) d.w,
     checkC ((fun _ _ => d.cS c + 3 * d.w + 1)) d.w (fun v R => R.r1 == v + R.r0)]

def consC (c : ℕ) : List Cmd :=
  d.kindG c 4 ++ d.subC c (d.c1A c) true 0 ++
    d.passC c (fun v k => Nat.blt v k) (fun _ => true) (fun z v => z == v) ++
    d.passC c (fun v k => !Nat.blt v k) (fun m => m != 1) (fun z v => z == v + 1) ++
    d.passC c (fun v k => Nat.blt k v) (fun m => m == 1) (fun z v => z == v - 1) ++
    d.passY c

/-- **Claim `c`**. -/
def claimCmds (c : ℕ) : List Cmd :=
  d.claimHead c ++ d.atomC c ++ d.negC c ++ d.impC c ++ d.allC c ++ d.consC c

set_option linter.flexible false in
theorem claimHead_block (c : ℕ) :
    Block x (d.claimHead c) ((decide (d.cA x c < d.M) && decide (d.cB x c < d.M) &&
      d.kind x (d.cA x c) == d.kind x (d.cB x c)) = true) := by
  intro R
  simp only [claimHead, execAll_setG, execAll_check, execAll_load, execAll_nil, cst, kindR, sel,
    ↓reduceIte, Bool.false_eq_true]
  simp only [cA, cB, kind, cS]
  by_cases h1 : fld x (d.claimBase + c * d.claimSize) d.w < d.M <;>
    by_cases h2 : fld x (d.claimBase + c * d.claimSize + d.w) d.w < d.M <;>
    by_cases h3 : fld x (fld x (d.claimBase + c * d.claimSize + d.w) d.w * d.nodeSize) 3 =
      fld x (fld x (d.claimBase + c * d.claimSize) d.w * d.nodeSize) 3
  all_goals simp [h1, h2, h3, Nat.blt_eq, blt_eq_false]
  exact fun h => h3 h.symm

theorem negC_block (c : ℕ) :
    Block x (d.negC c) (d.kind x (d.cA x c) = 1 →
      d.subP x c (d.c1 x c) (d.left x (d.cA x c)) (d.left x (d.cB x c)) (d.cK x c)) := by
  intro R
  simp only [negC, kindG, subC, List.cons_append, List.nil_append, execAll_setG, execAll_check,
    execAll_load, execAll_guard, execAll_nil, cst, kindR, leftR, rightR, dirR, cSR, sel, c1A,
    ↓reduceIte, Bool.false_eq_true]
  simp only [subP, cA, cB, cK, cM, cY, c1, kind, left, cS, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  rw [Bool.eq_iff_iff]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq, Nat.blt_eq, blt_eq_false,
      Nat.add_zero,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not]
  by_cases ht : fld x (fld x (d.claimBase + c * d.claimSize) d.w * d.nodeSize) 3 = 1
  · simp only [ht, true_implies, forall_const, Bool.not_eq_false, beq_iff_eq, iff_true,
      decide_eq_true_eq, Bool.and_eq_true, Bool.true_and]
  · simp [ht]

theorem atomC_block (c : ℕ) :
    Block x (d.atomC c) (d.kind x (d.cA x c) = 0 →
      d.left x (d.cA x c) = d.left x (d.cB x c) ∧
        d.subP x c (d.c1 x c) (d.right x (d.cA x c)) (d.right x (d.cB x c)) (d.cK x c)) := by
  intro R
  simp only [atomC, kindG, subC, List.cons_append, List.nil_append, execAll_setG, execAll_check,
    execAll_load, execAll_guard, execAll_nil, cst, kindR, leftR, rightR, dirR, cSR, sel, c1A,
    ↓reduceIte, Bool.false_eq_true]
  simp only [subP, cA, cB, cK, cM, cY, c1, kind, left, right, cS, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  rw [Bool.eq_iff_iff]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq, Nat.blt_eq, blt_eq_false,
      Nat.add_zero,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not]
  by_cases ht : fld x (fld x (d.claimBase + c * d.claimSize) d.w * d.nodeSize) 3 = 0
  · simp only [ht, true_implies, forall_const, Bool.not_eq_false, beq_iff_eq, iff_true,
      decide_eq_true_eq, Bool.and_eq_true, Bool.true_and]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1.symm, ?_⟩ <;> tauto
  · simp [ht]

theorem impC_block (c : ℕ) :
    Block x (d.impC c) (d.kind x (d.cA x c) = 2 →
      d.subP x c (d.c1 x c) (d.left x (d.cA x c)) (d.left x (d.cB x c)) (d.cK x c) ∧
        d.subP x c (d.c2 x c) (d.right x (d.cA x c)) (d.right x (d.cB x c)) (d.cK x c)) := by
  intro R
  simp only [impC, kindG, subC, List.cons_append, List.nil_append, List.append_assoc,
    execAll_setG, execAll_check, execAll_load, execAll_guard, execAll_nil, cst, kindR, leftR,
    rightR, dirR, cSR, sel, c1A, c2A, ↓reduceIte, Bool.false_eq_true]
  simp only [subP, cA, cB, cK, cM, cY, c1, c2, kind, left, right, cS, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  rw [Bool.eq_iff_iff]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq, Nat.blt_eq, blt_eq_false,
      Nat.add_zero,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not]
  by_cases ht : fld x (fld x (d.claimBase + c * d.claimSize) d.w * d.nodeSize) 3 = 2
  · simp only [ht, true_implies, forall_const, Bool.not_eq_false, beq_iff_eq, iff_true,
      decide_eq_true_eq, Bool.and_eq_true, Bool.true_and]
    tauto
  · simp [ht]

theorem allC_block (c : ℕ) :
    Block x (d.allC c) (d.kind x (d.cA x c) = 3 →
      d.subP x c (d.c1 x c) (d.left x (d.cA x c)) (d.left x (d.cB x c)) (d.cK x c + 1)) := by
  intro R
  simp only [allC, kindG, subC, List.cons_append, List.nil_append, execAll_setG, execAll_check,
    execAll_load, execAll_guard, execAll_nil, cst, kindR, leftR, rightR, dirR, cSR, sel, c1A,
    ↓reduceIte, Bool.false_eq_true]
  simp only [subP, cA, cB, cK, cM, cY, c1, kind, left, cS, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  rw [Bool.eq_iff_iff]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq, Nat.blt_eq, blt_eq_false,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not]
  by_cases ht : fld x (fld x (d.claimBase + c * d.claimSize) d.w * d.nodeSize) 3 = 3
  · simp only [ht, true_implies, forall_const, Bool.not_eq_false, beq_iff_eq, iff_true,
      decide_eq_true_eq, Bool.and_eq_true, Bool.true_and]
  · simp [ht]

theorem consC_block (c : ℕ) :
    Block x (d.consC c) (d.kind x (d.cA x c) = 4 →
      d.subP x c (d.c1 x c) (d.right x (d.cA x c)) (d.right x (d.cB x c)) (d.cK x c) ∧
      (d.left x (d.cA x c) < d.cK x c → d.left x (d.cB x c) = d.left x (d.cA x c)) ∧
      (¬ d.left x (d.cA x c) < d.cK x c → d.cM x c ≠ 1 →
        d.left x (d.cB x c) = d.left x (d.cA x c) + 1) ∧
      (d.cK x c < d.left x (d.cA x c) → d.cM x c = 1 →
        d.left x (d.cB x c) = d.left x (d.cA x c) - 1) ∧
      (d.left x (d.cA x c) = d.cK x c → d.cM x c = 1 →
        d.left x (d.cB x c) = d.cY x c + d.left x (d.cA x c))) := by
  intro R
  simp only [consC, passC, passY, kindG, subC, List.cons_append, List.nil_append,
    List.append_assoc, execAll_setG, execAll_check, execAll_load, execAll_guard, execAll_andG,
    execAll_nil, cst, kindR, leftR, rightR, dirR, cSR, sel, c1A, ↓reduceIte, Bool.false_eq_true]
  simp only [subP, cA, cB, cK, cM, cY, c1, kind, left, right, cS, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq, Nat.blt_eq, blt_eq_false,
      Nat.add_zero,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not,
    Bool.and_eq_true, Bool.true_and, Bool.and_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not]
  by_cases ht : fld x (fld x (d.claimBase + c * d.claimSize) d.w * d.nodeSize) 3 = 4
  · simp only [ht, true_implies, true_and, forall_const]
    simp only [Bool.not_eq_false, beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.and_eq_true, and_imp, and_assoc, ne_eq, decide_eq_true_iff, Nat.blt_eq,
          Bool.not_eq_true',
      Bool.not_eq_eq_eq_not, Bool.not_true, blt_eq_false]
  · simp [ht]

/-- **A claim's commands succeed exactly when the claim is checked.** -/
theorem claimCmds_block (c : ℕ) : Block x (d.claimCmds c) (d.claimOK x c = true) := by
  refine ((((((d.claimHead_block x c).append x (d.atomC_block x c)).append x
    (d.negC_block x c)).append x (d.impC_block x c)).append x (d.allC_block x c)).append x
    (d.consC_block x c)).congr x ?_
  have hk : d.kind x (d.cA x c) < 8 := fld_lt x _ 3
  have hcases : d.kind x (d.cA x c) = 0 ∨ d.kind x (d.cA x c) = 1 ∨ d.kind x (d.cA x c) = 2 ∨
      d.kind x (d.cA x c) = 3 ∨ d.kind x (d.cA x c) = 4 ∨ d.kind x (d.cA x c) = 5 ∨
      d.kind x (d.cA x c) = 6 ∨ d.kind x (d.cA x c) = 7 := by omega
  unfold claimOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rcases hcases with h | h | h | h | h | h | h | h <;>
    simp only [h, sub_iff, beq_iff_eq, Bool.and_eq_true, true_implies,
      OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat,
      one_ne_zero, zero_ne_one, false_implies, and_true, true_and, Nat.reduceEqDiff]
  first
    | tauto
    | (rw [renVar_iff]; tauto)

/-! ## The lines -/

/-- The line's pointer is in the table. -/
def headCmds (ℓ : ℕ) : List Cmd :=
  [setG true, checkC (fun _ _ => d.lA ℓ) d.w (fun v _ => Nat.blt v d.M)]

/-- K: the node is `a → x`, and `x` is `b → a`. -/
def kCmds (ℓ : ℕ) : List Cmd :=
  [guardC (fun _ _ => d.lA ℓ + d.w) 3 (· == 0),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   loadC true (fun _ _ => d.lA ℓ + d.w + 3) d.w,
   checkC (d.kindR false) 3 (fun v _ => v == 2),
   checkC (d.leftR false) d.w (fun v R => v == R.r1),
   loadC true (d.rightR false) d.w,
   checkC (d.kindR true) 3 (fun v _ => v == 2),
   loadC false (fun _ _ => d.lA ℓ + 2 * d.w + 3) d.w,
   checkC (d.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ + d.w + 3) d.w,
   checkC (d.rightR true) d.w (fun v R => v == R.r0)]

/-- S: the node is `p → q` with `p = a → (b → c)` and `q = (a → b) → (a → c)`. -/
def sCmds (ℓ : ℕ) : List Cmd :=
  [guardC (fun _ _ => d.lA ℓ + d.w) 3 (· == 1),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   checkC (d.kindR false) 3 (fun v _ => v == 2),
   loadC false (d.leftR false) d.w,
   loadC true (fun _ _ => d.lA ℓ + d.w + 3) d.w,
   checkC (d.kindR false) 3 (fun v _ => v == 2),
   checkC (d.leftR false) d.w (fun v R => v == R.r1),
   loadC false (d.rightR false) d.w,
   loadC true (fun _ _ => d.lA ℓ + 2 * d.w + 3) d.w,
   checkC (d.kindR false) 3 (fun v _ => v == 2),
   checkC (d.leftR false) d.w (fun v R => v == R.r1),
   loadC true (fun _ _ => d.lA ℓ + 3 * d.w + 3) d.w,
   checkC (d.rightR false) d.w (fun v R => v == R.r1),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   loadC false (d.rightR false) d.w,
   checkC (d.kindR false) 3 (fun v _ => v == 2),
   loadC true (d.leftR false) d.w,
   loadC false (fun _ _ => d.lA ℓ + d.w + 3) d.w,
   checkC (d.kindR true) 3 (fun v _ => v == 2),
   checkC (d.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ + 2 * d.w + 3) d.w,
   checkC (d.rightR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   loadC false (d.rightR false) d.w,
   loadC true (d.rightR false) d.w,
   loadC false (fun _ _ => d.lA ℓ + d.w + 3) d.w,
   checkC (d.kindR true) 3 (fun v _ => v == 2),
   checkC (d.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ + 3 * d.w + 3) d.w,
   checkC (d.rightR true) d.w (fun v R => v == R.r0)]

/-- CP: the node is `p → q` with `p = ¬b → ¬a` and `q = a → b`. -/
def cpCmds (ℓ : ℕ) : List Cmd :=
  [guardC (fun _ _ => d.lA ℓ + d.w) 3 (· == 2),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   checkC (d.kindR false) 3 (fun v _ => v == 2),
   loadC false (d.leftR false) d.w,
   checkC (d.kindR false) 3 (fun v _ => v == 2),
   loadC true (d.leftR false) d.w,
   loadC false (fun _ _ => d.lA ℓ + 2 * d.w + 3) d.w,
   checkC (d.kindR true) 3 (fun v _ => v == 1),
   checkC (d.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   loadC false (d.leftR false) d.w,
   loadC true (d.rightR false) d.w,
   loadC false (fun _ _ => d.lA ℓ + d.w + 3) d.w,
   checkC (d.kindR true) 3 (fun v _ => v == 1),
   checkC (d.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   loadC true (d.rightR false) d.w,
   loadC false (fun _ _ => d.lA ℓ + d.w + 3) d.w,
   checkC (d.kindR true) 3 (fun v _ => v == 2),
   checkC (d.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ + 2 * d.w + 3) d.w,
   checkC (d.rightR true) d.w (fun v R => v == R.r0)]

/-- `∀`-elimination: the node is `∀ φ → ψ`, and claim `a` (depth 0, mode 1) is about `φ`, `ψ`. -/
def allECmds (ℓ : ℕ) : List Cmd :=
  [guardC (fun _ _ => d.lA ℓ + d.w) 3 (· == 3),
   checkC (fun _ _ => d.lA ℓ + d.w + 3) d.w (fun v _ => Nat.blt v d.C),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   checkC (d.kindR false) 3 (fun v _ => v == 2),
   loadC false (d.leftR false) d.w,
   checkC (d.kindR false) 3 (fun v _ => v == 3),
   loadC false (d.leftR false) d.w,
   loadC true (fun _ _ => d.lA ℓ + d.w + 3) d.w,
   checkC (d.cSR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   loadC false (d.rightR false) d.w,
   checkC (fun r0 r1 => d.cSR true r0 r1 + d.w) d.w (fun v R => v == R.r0),
   checkC (fun r0 r1 => d.cSR true r0 r1 + 2 * d.w) d.w (fun v _ => v == 0),
   checkC (fun r0 r1 => d.cSR true r0 r1 + 3 * d.w) 1 (fun v _ => v == 1)]

/-- `∀` over `→`: the node is `∀ (φ' → ψ) → (φ → ∀ ψ)`, and claim `a` (depth 0, mode 0) is about
`φ`, `φ'`. -/
def allDCmds (ℓ : ℕ) : List Cmd :=
  [guardC (fun _ _ => d.lA ℓ + d.w) 3 (· == 4),
   checkC (fun _ _ => d.lA ℓ + d.w + 3) d.w (fun v _ => Nat.blt v d.C),
   loadC false (fun _ _ => d.lA ℓ) d.w,                          -- f
   checkC (d.kindR false) 3 (fun v _ => v == 2),
   loadC false (d.leftR false) d.w,                              -- p
   checkC (d.kindR false) 3 (fun v _ => v == 3),
   loadC false (d.leftR false) d.w,                              -- q
   checkC (d.kindR false) 3 (fun v _ => v == 2),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   loadC false (d.rightR false) d.w,                             -- r
   checkC (d.kindR false) 3 (fun v _ => v == 2),
   loadC false (d.rightR false) d.w,                             -- s
   checkC (d.kindR false) 3 (fun v _ => v == 3),
   loadC false (d.leftR false) d.w,                              -- left s
   loadC true (fun _ _ => d.lA ℓ) d.w,
   loadC true (d.leftR true) d.w,
   loadC true (d.leftR true) d.w,                                -- q
   checkC (d.rightR true) d.w (fun v R => v == R.r0),
   loadC true (fun _ _ => d.lA ℓ + d.w + 3) d.w,                 -- the claim
   loadC false (fun _ _ => d.lA ℓ) d.w,
   loadC false (d.rightR false) d.w,
   loadC false (d.leftR false) d.w,                              -- left r
   checkC (d.cSR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   loadC false (d.leftR false) d.w,
   loadC false (d.leftR false) d.w,
   loadC false (d.leftR false) d.w,                              -- left q
   checkC (fun r0 r1 => d.cSR true r0 r1 + d.w) d.w (fun v R => v == R.r0),
   checkC (fun r0 r1 => d.cSR true r0 r1 + 2 * d.w) d.w (fun v _ => v == 0),
   checkC (fun r0 r1 => d.cSR true r0 r1 + 3 * d.w) 1 (fun v _ => v == 0)]

/-- Modus ponens from lines `a` (`P`) and `b` (`P → Q`). -/
def mpCmds (ℓ : ℕ) : List Cmd :=
  [guardC (fun _ _ => d.lA ℓ + d.w) 3 (· == 5),
   checkC (fun _ _ => d.lA ℓ + d.w + 3) d.w (fun v _ => Nat.blt v ℓ),
   checkC (fun _ _ => d.lA ℓ + 2 * d.w + 3) d.w (fun v _ => Nat.blt v ℓ),
   loadC false (fun _ _ => d.lA ℓ + 2 * d.w + 3) d.w,
   loadC false (d.lAR false) d.w,
   loadC true (fun _ _ => d.lA ℓ + d.w + 3) d.w,
   loadC true (d.lAR true) d.w,
   checkC (d.kindR false) 3 (fun v _ => v == 2),
   checkC (d.leftR false) d.w (fun v R => v == R.r1),
   loadC true (fun _ _ => d.lA ℓ) d.w,
   checkC (d.rightR false) d.w (fun v R => v == R.r1)]

/-- Generalization of line `a`. -/
def genCmds (ℓ : ℕ) : List Cmd :=
  [guardC (fun _ _ => d.lA ℓ + d.w) 3 (· == 6),
   checkC (fun _ _ => d.lA ℓ + d.w + 3) d.w (fun v _ => Nat.blt v ℓ),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   checkC (d.kindR false) 3 (fun v _ => v == 3),
   loadC false (d.leftR false) d.w,
   loadC true (fun _ _ => d.lA ℓ + d.w + 3) d.w,
   checkC (d.lAR true) d.w (fun v R => v == R.r0)]

/-- Tag 7 is no justification. -/
def badCmds (ℓ : ℕ) : List Cmd :=
  [guardC (fun _ _ => d.lA ℓ + d.w) 3 (· == 7),
   checkC (fun _ _ => 0) 0 (fun _ _ => false)]

theorem headCmds_block (ℓ : ℕ) : Block x (d.headCmds ℓ) (d.fptr x ℓ < d.M) := by
  intro R
  simp [headCmds, fptr, lA, Nat.blt_eq, blt_eq_false]

theorem kCmds_block (ℓ : ℕ) :
    Block x (d.kCmds ℓ) (d.tag x ℓ = 0 →
      (d.isImp x (d.fptr x ℓ) (d.fa x ℓ) (d.right x (d.fptr x ℓ)) &&
        d.isImp x (d.right x (d.fptr x ℓ)) (d.fb x ℓ) (d.fa x ℓ)) = true) := by
  intro R
  simp only [kCmds, execAll_setG, execAll_check, execAll_load, execAll_guard, execAll_nil,
    kindR, leftR, rightR, cSR, lAR, sel, lA, ↓reduceIte, Bool.false_eq_true]
  simp only [isImp, isNeg, tag, fptr, fa, fb, fc, kind, left, right, cA, cB, cK, cM, cS,
    Bool.and_eq_true, beq_iff_eq]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq, Nat.blt_eq, blt_eq_false,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
  by_cases ht : fld x (d.lineBase + ℓ * d.lineSize + d.w) 3 = 0
  · simp only [ht, true_implies, forall_const, iff_true, true_and, and_imp, and_assoc]
  · simp [ht]
theorem sCmds_block (ℓ : ℕ) :
    Block x (d.sCmds ℓ) (d.tag x ℓ = 1 →
      (d.kind x (d.fptr x ℓ) == 2 &&
        d.isImp x (d.left x (d.fptr x ℓ)) (d.fa x ℓ) (d.right x (d.left x (d.fptr x ℓ))) &&
        d.isImp x (d.right x (d.left x (d.fptr x ℓ))) (d.fb x ℓ) (d.fc x ℓ) &&
        d.kind x (d.right x (d.fptr x ℓ)) == 2 &&
        d.isImp x (d.left x (d.right x (d.fptr x ℓ))) (d.fa x ℓ) (d.fb x ℓ) &&
        d.isImp x (d.right x (d.right x (d.fptr x ℓ))) (d.fa x ℓ) (d.fc x ℓ)) = true) := by
  intro R
  simp only [sCmds, execAll_setG, execAll_check, execAll_load, execAll_guard, execAll_nil,
    kindR, leftR, rightR, cSR, lAR, sel, lA, ↓reduceIte, Bool.false_eq_true]
  simp only [isImp, isNeg, tag, fptr, fa, fb, fc, kind, left, right, cA, cB, cK, cM, cS,
    Bool.and_eq_true, beq_iff_eq]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq, Nat.blt_eq, blt_eq_false,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
  by_cases ht : fld x (d.lineBase + ℓ * d.lineSize + d.w) 3 = 1
  · simp only [ht, true_implies, forall_const, iff_true, true_and, and_imp, and_assoc]
  · simp [ht]
theorem cpCmds_block (ℓ : ℕ) :
    Block x (d.cpCmds ℓ) (d.tag x ℓ = 2 →
      (d.kind x (d.fptr x ℓ) == 2 && d.kind x (d.left x (d.fptr x ℓ)) == 2 &&
        d.isNeg x (d.left x (d.left x (d.fptr x ℓ))) (d.fb x ℓ) &&
        d.isNeg x (d.right x (d.left x (d.fptr x ℓ))) (d.fa x ℓ) &&
        d.isImp x (d.right x (d.fptr x ℓ)) (d.fa x ℓ) (d.fb x ℓ)) = true) := by
  intro R
  simp only [cpCmds, execAll_setG, execAll_check, execAll_load, execAll_guard, execAll_nil,
    kindR, leftR, rightR, cSR, lAR, sel, lA, ↓reduceIte, Bool.false_eq_true]
  simp only [isImp, isNeg, tag, fptr, fa, fb, fc, kind, left, right, cA, cB, cK, cM, cS,
    Bool.and_eq_true, beq_iff_eq]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq, Nat.blt_eq, blt_eq_false,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
  by_cases ht : fld x (d.lineBase + ℓ * d.lineSize + d.w) 3 = 2
  · simp only [ht, true_implies, forall_const, iff_true, true_and, and_imp, and_assoc]
  · simp [ht]
theorem allECmds_block (ℓ : ℕ) :
    Block x (d.allECmds ℓ) (d.tag x ℓ = 3 →
      d.fa x ℓ < d.C ∧ d.kind x (d.fptr x ℓ) = 2 ∧ d.kind x (d.left x (d.fptr x ℓ)) = 3 ∧
      d.cA x (d.fa x ℓ) = d.left x (d.left x (d.fptr x ℓ)) ∧
      d.cB x (d.fa x ℓ) = d.right x (d.fptr x ℓ) ∧ d.cK x (d.fa x ℓ) = 0 ∧
      d.cM x (d.fa x ℓ) = 1) := by
  intro R
  simp only [allECmds, execAll_setG, execAll_check, execAll_load, execAll_guard, execAll_nil,
    kindR, leftR, rightR, cSR, lAR, sel, lA, ↓reduceIte, Bool.false_eq_true]
  simp only [isImp, isNeg, tag, fptr, fa, fb, fc, kind, left, right, cA, cB, cK, cM, cS,
    Bool.and_eq_true, beq_iff_eq]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq, Nat.blt_eq, blt_eq_false,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
  by_cases ht : fld x (d.lineBase + ℓ * d.lineSize + d.w) 3 = 3
  · simp only [ht, true_implies, forall_const, iff_true, true_and, and_imp, and_assoc]
  · simp [ht]
theorem allDCmds_block (ℓ : ℕ) :
    Block x (d.allDCmds ℓ) (d.tag x ℓ = 4 →
      d.fa x ℓ < d.C ∧ d.kind x (d.fptr x ℓ) = 2 ∧ d.kind x (d.left x (d.fptr x ℓ)) = 3 ∧
      d.kind x (d.left x (d.left x (d.fptr x ℓ))) = 2 ∧ d.kind x (d.right x (d.fptr x ℓ)) = 2 ∧
      d.kind x (d.right x (d.right x (d.fptr x ℓ))) = 3 ∧
      d.left x (d.right x (d.right x (d.fptr x ℓ))) = d.right x (d.left x (d.left x (d.fptr x ℓ))) ∧
      d.cA x (d.fa x ℓ) = d.left x (d.right x (d.fptr x ℓ)) ∧
      d.cB x (d.fa x ℓ) = d.left x (d.left x (d.left x (d.fptr x ℓ))) ∧
      d.cK x (d.fa x ℓ) = 0 ∧ d.cM x (d.fa x ℓ) = 0) := by
  intro R
  simp only [allDCmds, execAll_setG, execAll_check, execAll_load, execAll_guard, execAll_nil,
    kindR, leftR, rightR, cSR, lAR, sel, lA, ↓reduceIte, Bool.false_eq_true]
  simp only [isImp, isNeg, tag, fptr, fa, fb, fc, kind, left, right, cA, cB, cK, cM, cS,
    Bool.and_eq_true, beq_iff_eq]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq, Nat.blt_eq, blt_eq_false,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
  by_cases ht : fld x (d.lineBase + ℓ * d.lineSize + d.w) 3 = 4
  · simp only [ht, true_implies, forall_const, iff_true, true_and, and_imp, and_assoc]
    tauto
  · simp [ht]
theorem mpCmds_block (ℓ : ℕ) :
    Block x (d.mpCmds ℓ) (d.tag x ℓ = 5 →
      d.fa x ℓ < ℓ ∧ d.fb x ℓ < ℓ ∧
        d.isImp x (d.fptr x (d.fb x ℓ)) (d.fptr x (d.fa x ℓ)) (d.fptr x ℓ) = true) := by
  intro R
  simp only [mpCmds, execAll_setG, execAll_check, execAll_load, execAll_guard, execAll_nil,
    kindR, leftR, rightR, cSR, lAR, sel, lA, ↓reduceIte, Bool.false_eq_true]
  simp only [isImp, isNeg, tag, fptr, fa, fb, fc, kind, left, right, cA, cB, cK, cM, cS,
    Bool.and_eq_true, beq_iff_eq]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq, Nat.blt_eq, blt_eq_false,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
  by_cases ht : fld x (d.lineBase + ℓ * d.lineSize + d.w) 3 = 5
  · simp only [ht, true_implies, forall_const, iff_true, true_and, and_imp, and_assoc]
  · simp [ht]
theorem genCmds_block (ℓ : ℕ) :
    Block x (d.genCmds ℓ) (d.tag x ℓ = 6 →
      d.fa x ℓ < ℓ ∧ d.kind x (d.fptr x ℓ) = 3 ∧ d.left x (d.fptr x ℓ) = d.fptr x (d.fa x ℓ)) := by
  intro R
  simp only [genCmds, execAll_setG, execAll_check, execAll_load, execAll_guard, execAll_nil,
    kindR, leftR, rightR, cSR, lAR, sel, lA, ↓reduceIte, Bool.false_eq_true]
  simp only [isImp, isNeg, tag, fptr, fa, fb, fc, kind, left, right, cA, cB, cK, cM, cS,
    Bool.and_eq_true, beq_iff_eq]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq, Nat.blt_eq, blt_eq_false,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
  by_cases ht : fld x (d.lineBase + ℓ * d.lineSize + d.w) 3 = 6
  · simp only [ht, true_implies, forall_const, iff_true, true_and, and_imp, and_assoc]
    tauto
  · simp [ht]
theorem badCmds_block (ℓ : ℕ) : Block x (d.badCmds ℓ) (d.tag x ℓ ≠ 7) := by
  intro R
  simp only [badCmds, execAll_guard, execAll_check, execAll_nil, tag, lA]
  by_cases ht : fld x (d.lineBase + ℓ * d.lineSize + d.w) 3 = 7 <;> simp [ht]

/-- **A line**: its pointer is in the table, and the checks for its tag. -/
def lineCmds (ℓ : ℕ) : List Cmd :=
  d.headCmds ℓ ++ d.kCmds ℓ ++ d.sCmds ℓ ++ d.cpCmds ℓ ++ d.allECmds ℓ ++ d.allDCmds ℓ ++
    d.mpCmds ℓ ++ d.genCmds ℓ ++ d.badCmds ℓ

theorem lineCmds_block (ℓ : ℕ) : Block x (d.lineCmds ℓ) (d.lineOK x ℓ = true) := by
  refine ((((((((d.headCmds_block x ℓ).append x (d.kCmds_block x ℓ)).append x
    (d.sCmds_block x ℓ)).append x (d.cpCmds_block x ℓ)).append x (d.allECmds_block x ℓ)).append x
    (d.allDCmds_block x ℓ)).append x (d.mpCmds_block x ℓ)).append x (d.genCmds_block x ℓ)).append x
    (d.badCmds_block x ℓ) |>.congr x ?_
  have ht : d.tag x ℓ < 8 := fld_lt x _ 3
  unfold FDims.lineOK
  rcases (by omega : d.tag x ℓ = 0 ∨ d.tag x ℓ = 1 ∨ d.tag x ℓ = 2 ∨ d.tag x ℓ = 3 ∨
    d.tag x ℓ = 4 ∨ d.tag x ℓ = 5 ∨ d.tag x ℓ = 6 ∨ d.tag x ℓ = 7)
    with h | h | h | h | h | h | h | h <;>
    simp [h, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

/-! ## The target -/

/-- The node at the end of a path (`false` left, `true` right) from the last line's node. -/
def nodeAt (path : List Bool) : ℕ :=
  path.foldl (fun n dir => if dir then d.right x n else d.left x n) (d.fptr x (d.N - 1))

/-- Go to the node at the end of `path`, in register 0. -/
def chaseCmds (path : List Bool) : List Cmd :=
  loadC false (fun _ _ => d.lA (d.N - 1)) d.w :: path.map fun dir => loadC false (d.dirR dir false)
      d.w

theorem execAll_steps (path : List Bool) (rest : List Cmd) (R : Regs) (n : ℕ) :
    execAll x ((path.map fun dir => loadC false (d.dirR dir false) d.w) ++ rest) { R with r0 := n }
        =
    execAll x rest
      { R with r0 := (path.foldl (fun n dir => if dir then d.right x n else d.left x n) n) } := by
  induction path generalizing n with
  | nil => rfl
  | cons dir path ih =>
    rw [List.map_cons, List.cons_append, execAll_load]
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte, dirR, leftR, sel]
      exact ih _
    · simp only [↓reduceIte, dirR, rightR, sel]
      exact ih _

theorem execAll_chase (path : List Bool) (rest : List Cmd) (R : Regs) :
    execAll x (d.chaseCmds path ++ rest) R = execAll x rest { R with r0 := d.nodeAt x path } := by
  rw [chaseCmds, List.cons_append, execAll_load]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [d.execAll_steps x path rest _ _]
  rfl

theorem nodeAt_left (path : List Bool) :
    d.nodeAt x (path ++ [false]) = d.left x (d.nodeAt x path) := by
  simp [nodeAt, List.foldl_append]

theorem nodeAt_right (path : List Bool) :
    d.nodeAt x (path ++ [true]) = d.right x (d.nodeAt x path) := by
  simp [nodeAt, List.foldl_append]

/-- The argument list `xs` sits at the end of `path`. -/
def argsCmds : List Bool → List ℕ → List Cmd
  | path, [] => setG true :: d.chaseCmds path ++ [checkC (d.kindR false) 3 (fun v _ => v == 5)]
  | path, v :: vs => setG true :: d.chaseCmds path ++
      [checkC (d.kindR false) 3 (fun u _ => u == 4), checkC (d.leftR false) d.w (fun u _ => u ==
          v)] ++
      argsCmds (path ++ [true]) vs

/-- The formula `ψ` sits at the end of `path`. -/
def formCmds : List Bool → Formula → List Cmd
  | path, .atom r xs => setG true :: d.chaseCmds path ++
      [checkC (d.kindR false) 3 (fun v _ => v == 0), checkC (d.leftR false) d.w (fun v _ => v ==
          r)] ++
      d.argsCmds (path ++ [true]) xs
  | path, .neg φ => setG true :: d.chaseCmds path ++
      [checkC (d.kindR false) 3 (fun v _ => v == 1)] ++ formCmds (path ++ [false]) φ
  | path, .imp φ ψ => setG true :: d.chaseCmds path ++
      [checkC (d.kindR false) 3 (fun v _ => v == 2)] ++ formCmds (path ++ [false]) φ ++
        formCmds (path ++ [true]) ψ
  | path, .all φ => setG true :: d.chaseCmds path ++
      [checkC (d.kindR false) 3 (fun v _ => v == 3)] ++ formCmds (path ++ [false]) φ

theorem argsCmds_block : ∀ (xs : List ℕ) (path : List Bool),
    Block x (d.argsCmds path xs) (d.isArgs x xs (d.nodeAt x path) = true) := by
  intro xs
  induction xs with
  | nil =>
    intro path R
    simp only [argsCmds, List.cons_append, execAll_setG]
    rw [d.execAll_chase]
    simp only [execAll_check, execAll_nil, kindR, sel, Bool.false_eq_true, ↓reduceIte, isArgs,
      kind]
    split_ifs <;> simp_all
  | cons v vs ih =>
    intro path R
    simp only [argsCmds, List.cons_append, List.append_assoc, execAll_setG]
    rw [d.execAll_chase]
    simp only [execAll_check, kindR, leftR, sel, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      isArgs]
    rw [← d.nodeAt_right x path]
    have h := ih (path ++ [true]) { R with r0 := d.nodeAt x path, g := true }
    split_ifs with h1 h2
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1
      simp [kind, h1]
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not] at h1 h2
      simp [kind, left, h1, h2]
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not] at h1 h2
      rw [h]
      simp [kind, left, h1, h2]

theorem formCmds_block : ∀ (ψ : Formula) (path : List Bool),
    Block x (d.formCmds path ψ) (d.isForm x ψ (d.nodeAt x path) = true) := by
  intro ψ
  induction ψ with
  | atom r xs =>
    intro path R
    simp only [formCmds, List.cons_append, List.append_assoc, execAll_setG]
    rw [d.execAll_chase]
    simp only [execAll_check, kindR, leftR, sel, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      isForm]
    rw [← d.nodeAt_right x path]
    have h := d.argsCmds_block x xs (path ++ [true]) { R with r0 := d.nodeAt x path, g := true }
    split_ifs with h1 h2
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1
      simp [kind, h1]
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not] at h1 h2
      simp [kind, left, h1, h2]
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not] at h1 h2
      rw [h]
      simp [kind, left, h1, h2]
  | neg φ ih | all φ ih =>
    intro path R
    simp only [formCmds, List.cons_append, List.append_assoc, execAll_setG]
    rw [d.execAll_chase, execAll_check]
    simp only [kindR, sel, Bool.false_eq_true, ↓reduceIte, List.nil_append, isForm]
    rw [← d.nodeAt_left x path]
    split_ifs with h
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
      simp [kind, h]
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not] at h
      rw [ih (path ++ [false])]
      simp [kind, h]
  | imp φ ψ ihφ ihψ =>
    intro path R
    simp only [formCmds, List.cons_append, List.append_assoc, execAll_setG]
    rw [d.execAll_chase, execAll_check]
    simp only [kindR, sel, Bool.false_eq_true, ↓reduceIte, List.nil_append, isForm]
    rw [← d.nodeAt_left x path, ← d.nodeAt_right x path]
    split_ifs with h
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
      simp [kind, h]
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not] at h
      have hb := ((ihφ (path ++ [false])).append x (ihψ (path ++ [true])))
        { R with r0 := d.nodeAt x path, g := true }
      rw [hb]
      simp [kind, h]

/-! ## The whole program -/

/-- **The first-order checker for derivations of `φ`, as a register program.** -/
def encCmds (φ : Formula) : List Cmd :=
  (List.range d.M).flatMap d.tableCmds ++ (List.range d.C).flatMap d.claimCmds ++
    (List.range d.N).flatMap d.lineCmds ++ (if d.N = 0 then [failC] else d.formCmds [] φ)

/-- **It succeeds exactly when `encCheckFor φ` holds.** -/
theorem encCmds_block (φ : Formula) : Block x (d.encCmds φ) (d.encCheckFor x φ = true) := by
  have h1 := Block.flatMap x (List.range d.M) d.tableCmds (fun n => d.nodeOK x n = true)
    fun n _ => d.tableCmds_block x n
  have h2 := Block.flatMap x (List.range d.C) d.claimCmds (fun c => d.claimOK x c = true)
    fun c _ => d.claimCmds_block x c
  have h3 := Block.flatMap x (List.range d.N) d.lineCmds (fun ℓ => d.lineOK x ℓ = true)
    fun ℓ _ => d.lineCmds_block x ℓ
  have h4 : Block x (if d.N = 0 then [failC] else d.formCmds [] φ)
      (0 < d.N ∧ d.isForm x φ (d.fptr x (d.N - 1)) = true) := by
    split_ifs with hN
    · intro R; simp [hN]
    · exact (d.formCmds_block x φ []).congr x (by simp [nodeAt]; omega)
  refine (((h1.append x h2).append x h3).append x h4).congr x ?_
  simp [encCheckFor, encCheck, tableOK, claimsOK, List.all_eq_true, and_assoc]

/-! ## Every command fits -/

section
variable {V : ℕ} (h0 : 2 ^ 0 ≤ V) (h1 : 2 ^ 1 ≤ V) (h3 : 2 ^ 3 ≤ V) (hw : 2 ^ d.w ≤ V)
include h0 h1 h3 hw

/-- One command of the program fits. -/
macro "cmd_ok" : tactic => `(tactic| first
  | exact Dims.cmdOK_load _ _ _ (by assumption)
  | exact Dims.cmdOK_guard _ _ _ (by assumption)
  | exact Dims.cmdOK_check _ _ _ (by assumption)
  | exact Dims.cmdOK_setG _ (by assumption)
  | exact Dims.cmdOK_fail (by assumption)
  | exact cmdOK_guardR _ _ _ (by assumption)
  | exact cmdOK_andG _ _ _ (by assumption))

/-- Every command of a list of commands fits. -/
macro "cmds_ok" : tactic => `(tactic| repeat (first
  | (intro c hc; simp at hc; done)
  | (rw [List.forall_mem_cons]; refine ⟨by cmd_ok, ?_⟩)))

omit h0 h1 h3 in
theorem chase_ok (path : List Bool) : ∀ c ∈ d.chaseCmds path, CmdOK V c := by
  intro c hc
  simp only [chaseCmds, List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | ⟨_, -, rfl⟩ <;> cmd_ok

omit h1 in
theorem args_ok : ∀ (xs : List ℕ) (path : List Bool), ∀ c ∈ d.argsCmds path xs, CmdOK V c := by
  have : 1 ≤ V := by simpa using h0
  intro xs
  induction xs with
  | nil =>
    intro path
    simp only [argsCmds, List.cons_append, List.forall_mem_cons, List.forall_mem_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨by cmd_ok, d.chase_ok hw path, by cmd_ok⟩
  | cons v vs ih =>
    intro path
    simp only [argsCmds, List.cons_append, List.forall_mem_cons, List.forall_mem_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨by cmd_ok, ⟨d.chase_ok hw path, by cmd_ok, by cmd_ok⟩, ih _⟩

omit h1 in
theorem form_ok : ∀ (ψ : Formula) (path : List Bool), ∀ c ∈ d.formCmds path ψ, CmdOK V c := by
  have : 1 ≤ V := by simpa using h0
  intro ψ
  induction ψ with
  | atom r xs =>
    intro path
    simp only [formCmds, List.cons_append, List.forall_mem_cons, List.forall_mem_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨by cmd_ok, ⟨d.chase_ok hw path, by cmd_ok, by cmd_ok⟩,
      d.args_ok h0 h3 hw xs _⟩
  | neg φ ih | all φ ih =>
    intro path
    simp only [formCmds, List.cons_append, List.forall_mem_cons, List.forall_mem_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨by cmd_ok, ⟨d.chase_ok hw path, by cmd_ok⟩, ih _⟩
  | imp φ ψ ihφ ihψ =>
    intro path
    simp only [formCmds, List.cons_append, List.forall_mem_cons, List.forall_mem_append,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨by cmd_ok, ⟨⟨d.chase_ok hw path, by cmd_ok⟩, ihφ _⟩, ihψ _⟩

omit h1 in
theorem table_ok (n : ℕ) : ∀ c ∈ d.tableCmds n, CmdOK V c := by
  have : 1 ≤ V := by simpa using h0
  simp only [tableCmds]
  cmds_ok

theorem claim_ok (c : ℕ) : ∀ c' ∈ d.claimCmds c, CmdOK V c' := by
  simp only [claimCmds, claimHead, atomC, negC, impC, allC, consC, passC, passY, kindG, subC,
    List.cons_append, List.nil_append]
  have : 1 ≤ V := by simpa using h0
  cmds_ok

theorem line_ok (ℓ : ℕ) : ∀ c ∈ d.lineCmds ℓ, CmdOK V c := by
  simp only [lineCmds, headCmds, kCmds, sCmds, cpCmds, allECmds, allDCmds, mpCmds, genCmds,
    badCmds, List.cons_append, List.nil_append]
  have : 1 ≤ V := by simpa using h0
  cmds_ok

end

theorem encCmds_ok (hw3 : 3 ≤ d.w) (φ : Formula) : ∀ c ∈ d.encCmds φ, CmdOK (2 ^ d.w) c := by
  have hw : 2 ^ d.w ≤ 2 ^ d.w := le_rfl
  have h3 : 2 ^ 3 ≤ 2 ^ d.w := Nat.pow_le_pow_right (by norm_num) hw3
  have h1 : 2 ^ 1 ≤ 2 ^ d.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h0 : 2 ^ 0 ≤ 2 ^ d.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  intro c hc
  simp only [encCmds, List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with ((⟨n, -, hc⟩ | ⟨c', -, hc⟩) | ⟨ℓ, -, hc⟩) | hc
  · exact d.table_ok h0 h3 hw n c hc
  · exact d.claim_ok h0 h1 h3 hw c' c hc
  · exact d.line_ok h0 h1 h3 hw ℓ c hc
  · split_ifs at hc
    · simp only [List.mem_singleton] at hc; subst hc
      exact Dims.cmdOK_fail (by simpa using h0)
    · exact d.form_ok h0 h3 hw φ [] c hc

/-! ## The branching program -/

/-- **The branching program for first-order derivations of `φ`.** -/
def encProgram (φ : Formula) : Program := RegProg.toProgram (2 ^ d.w) (d.encCmds φ)

/-- **It computes `encCheckFor φ`**: it ends in sink 1 exactly on the encodings of derivations of
`φ`. -/
theorem encProgram_eval (hw3 : 3 ≤ d.w) (φ : Formula) (xs : List Bool) :
    (d.encProgram φ).eval xs = if d.encCheckFor (fun n => xs.getD n false) φ then 1 else 0 := by
  rw [encProgram, RegProg.eval_toProgram _ (Nat.two_pow_pos _) (d.encCmds_ok hw3 φ),
    Bool.eq_iff_iff.2 (d.encCmds_block (fun n => xs.getD n false) φ ⟨0, 0, false⟩)]

end FDims

end FOL

end Ant
