import Lpl.RegProg

/-!
# The derivation checker as a register program

`encCheckFor φ` written in the register language of `Lpl/RegProg.lean`, so that it compiles to a
branching program of polynomial size. Every check of `encCheckFor` compares fields after a few
pointer lookups; two registers hold the pointers, and a field is compared with a register or a
constant as it is read:

* the table: for each node, under the guard "kind ≠ 0", its kind is at most 4 and its children are
  below it;
* each line: its pointer is in the table; then, under the guard "tag = t", the checks of K, S, CP
  or modus ponens, re-deriving pointers from the line's own pointer when both registers are taken;
* the target: each subformula of `φ` is checked at the end of its path from the last line's node,
  re-chased from the root, so one register suffices.

**`execAll_encProg`**: the program succeeds exactly when `encCheckFor φ` holds.
-/

-- the line blocks share one simp set; not every lemma in it is used by every block
set_option linter.unusedSimpArgs false

namespace Ant

namespace RegProg

/-- Load a field into register 0 (`r = false`) or 1. -/
def loadC (r : Bool) (addr : ℕ → ℕ → ℕ) (k : ℕ) : Cmd :=
  ⟨addr, k, fun v R => some (if r then { R with r1 := v } else { R with r0 := v })⟩

/-- Set the guard from a field. -/
def guardC (addr : ℕ → ℕ → ℕ) (k : ℕ) (p : ℕ → Bool) : Cmd :=
  ⟨addr, k, fun v R => some { R with g := p v }⟩

/-- Set the guard. -/
def setG (b : Bool) : Cmd := ⟨fun _ _ => 0, 0, fun _ R => some { R with g := b }⟩

/-- Under the guard, the field must satisfy `p` (with the registers). -/
def checkC (addr : ℕ → ℕ → ℕ) (k : ℕ) (p : ℕ → Regs → Bool) : Cmd :=
  ⟨addr, k, fun v R => if R.g && !(p v R) then none else some R⟩

/-- Fail. -/
def failC : Cmd := ⟨fun _ _ => 0, 0, fun _ _ => none⟩

variable (x : ℕ → Bool)

@[simp] theorem execAll_nil (R : Regs) : execAll x [] R = some R := rfl

@[simp] theorem execAll_load (r : Bool) (addr : ℕ → ℕ → ℕ) (k : ℕ) (cs : List Cmd) (R : Regs) :
    execAll x (loadC r addr k :: cs) R =
      execAll x cs (if r then { R with r1 := fld x (addr R.r0 R.r1) k }
        else { R with r0 := fld x (addr R.r0 R.r1) k }) := rfl

@[simp] theorem execAll_guard (addr : ℕ → ℕ → ℕ) (k : ℕ) (p : ℕ → Bool) (cs : List Cmd)
    (R : Regs) :
    execAll x (guardC addr k p :: cs) R =
      execAll x cs { R with g := p (fld x (addr R.r0 R.r1) k) } := rfl

@[simp] theorem execAll_setG (b : Bool) (cs : List Cmd) (R : Regs) :
    execAll x (setG b :: cs) R = execAll x cs { R with g := b } := rfl

@[simp] theorem execAll_check (addr : ℕ → ℕ → ℕ) (k : ℕ) (p : ℕ → Regs → Bool) (cs : List Cmd)
    (R : Regs) :
    execAll x (checkC addr k p :: cs) R =
      if R.g && !(p (fld x (addr R.r0 R.r1) k) R) then none else execAll x cs R := by
  simp only [execAll, exec, checkC]
  split_ifs <;> rfl

@[simp] theorem execAll_fail (cs : List Cmd) (R : Regs) : execAll x (failC :: cs) R = none := rfl

theorem execAll_append (A B : List Cmd) (R : Regs) :
    execAll x (A ++ B) R = (execAll x A R).bind (execAll x B) := by
  induction A generalizing R with
  | nil => rfl
  | cons c A ih =>
    simp only [List.cons_append, execAll]
    split <;> simp [ih]

theorem isSome_ite_none {c : Prop} [Decidable c] {o : Option Regs} :
    (if c then none else o).isSome = true ↔ ¬c ∧ o.isSome = true := by
  split_ifs <;> simp [*]

/-- A block that succeeds from any registers exactly when `P` holds. -/
def Block (cs : List Cmd) (P : Prop) : Prop := ∀ R, (execAll x cs R).isSome ↔ P

theorem Block.append {A B : List Cmd} {P Q : Prop} (hA : Block x A P) (hB : Block x B Q) :
    Block x (A ++ B) (P ∧ Q) := by
  intro R
  rw [execAll_append]
  cases h : execAll x A R with
  | none =>
    have := (hA R).not.1 (by simp [h])
    simp [this]
  | some R' =>
    have := (hA R).1 (by simp [h])
    simp [this, hB R']

theorem Block.nil : Block x [] True := fun R => by simp

theorem Block.congr {cs : List Cmd} {P Q : Prop} (h : Block x cs P) (e : P ↔ Q) : Block x cs Q :=
  fun R => (h R).trans e

theorem Block.flatMap {α : Type} (L : List α) (f : α → List Cmd) (P : α → Prop)
    (h : ∀ a ∈ L, Block x (f a) (P a)) : Block x (L.flatMap f) (∀ a ∈ L, P a) := by
  induction L with
  | nil => intro R; simp
  | cons a L ih =>
    intro R
    rw [List.flatMap_cons]
    have := (h a List.mem_cons_self).append x (ih fun b hb => h b (List.mem_cons_of_mem _ hb)) R
    rw [this]; simp

end RegProg

namespace Dims

open RegProg

variable (d : Dims) (x : ℕ → Bool)

/-! ## The table -/

/-- Node `n`: under "kind ≠ 0", its kind is at most 4 and its children are below it. -/
def tableCmds (n : ℕ) : List Cmd :=
  [guardC (fun _ _ => n * d.nodeSize) 3 (fun v => v != 0),
   checkC (fun _ _ => n * d.nodeSize) 3 (fun v _ => decide (v ≤ 4)),
   checkC (fun _ _ => n * d.nodeSize + 3) d.w (fun v _ => decide (v < n)),
   checkC (fun _ _ => n * d.nodeSize + 3 + d.w) d.w (fun v _ => decide (v < n))]

theorem tableCmds_block (n : ℕ) :
    Block x (d.tableCmds n)
      ((d.kind x n == 0 || (decide (d.kind x n ≤ 4) && decide (d.left x n < n) &&
        decide (d.right x n < n))) = true) := by
  intro R
  simp only [tableCmds, execAll_guard, execAll_check, execAll_nil]
  simp only [kind, left, right]
  by_cases h0 : fld x (n * d.nodeSize) 3 = 0
  · simp [h0]
  · by_cases h1 : fld x (n * d.nodeSize) 3 ≤ 4 <;>
    by_cases h2 : fld x (n * d.nodeSize + 3) d.w < n <;>
    by_cases h3 : fld x (n * d.nodeSize + 3 + d.w) d.w < n <;>
    simp [h0, h1, h2, h3]

/-! ## The lines -/

/-- Where line `ℓ`'s fields are. -/
def lA (ℓ : ℕ) : ℕ := d.lineBase + ℓ * d.lineSize

/-- Address of a node field, the node in register 0 or 1. -/
def kindR (r : Bool) : ℕ → ℕ → ℕ := fun r0 r1 => (if r then r1 else r0) * d.nodeSize
def leftR (r : Bool) : ℕ → ℕ → ℕ := fun r0 r1 => (if r then r1 else r0) * d.nodeSize + 3
def rightR (r : Bool) : ℕ → ℕ → ℕ := fun r0 r1 => (if r then r1 else r0) * d.nodeSize + 3 + d.w

/-- The line's pointer is in the table. -/
def headCmds (ℓ : ℕ) : List Cmd :=
  [setG true, checkC (fun _ _ => d.lA ℓ) d.w (fun v _ => decide (v < d.M))]

/-- K: the node is `a → x`, and `x` is `b → a`. -/
def kCmds (ℓ : ℕ) : List Cmd :=
  [guardC (fun _ _ => d.lA ℓ + d.w) 2 (· == 0),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   loadC true (fun _ _ => d.lA ℓ + d.w + 2) d.w,
   checkC (d.kindR false) 3 (fun v _ => v == 4),
   checkC (d.leftR false) d.w (fun v R => v == R.r1),
   loadC true (d.rightR false) d.w,
   checkC (d.kindR true) 3 (fun v _ => v == 4),
   loadC false (fun _ _ => d.lA ℓ + 2 * d.w + 2) d.w,
   checkC (d.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ + d.w + 2) d.w,
   checkC (d.rightR true) d.w (fun v R => v == R.r0)]

theorem headCmds_block (ℓ : ℕ) : Block x (d.headCmds ℓ) (d.fptr x ℓ < d.M) := by
  intro R
  simp [headCmds, fptr, lA]

theorem kCmds_block (ℓ : ℕ) :
    Block x (d.kCmds ℓ) (d.tag x ℓ = 0 →
      (d.isImp x (d.fptr x ℓ) (d.fa x ℓ) (d.right x (d.fptr x ℓ)) &&
        d.isImp x (d.right x (d.fptr x ℓ)) (d.fb x ℓ) (d.fa x ℓ)) = true) := by
  intro R
  simp only [kCmds, execAll_guard, execAll_load, execAll_check, execAll_nil, kindR, leftR,
    rightR, ↓reduceIte, Bool.false_eq_true]
  simp only [isImp, tag, fptr, fa, fb, kind, left, right, lA, Bool.and_eq_true, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not]
  by_cases ht : fld x (d.lineBase + ℓ * d.lineSize + d.w) 2 = 0
  · simp only [ht, true_implies, forall_const, Bool.not_eq_false, beq_iff_eq, iff_true,
      decide_eq_true_eq, Bool.and_eq_true]
    tauto
  · simp [ht]

/-- S: the node is `p → q` with `p = a → (b → c)` and `q = (a → b) → (a → c)`. -/
def sCmds (ℓ : ℕ) : List Cmd :=
  [guardC (fun _ _ => d.lA ℓ + d.w) 2 (· == 1),
   loadC false (fun _ _ => d.lA ℓ) d.w,                         -- f
   checkC (d.kindR false) 3 (fun v _ => v == 4),
   loadC false (d.leftR false) d.w,                             -- p
   loadC true (fun _ _ => d.lA ℓ + d.w + 2) d.w,                -- a
   checkC (d.kindR false) 3 (fun v _ => v == 4),
   checkC (d.leftR false) d.w (fun v R => v == R.r1),
   loadC false (d.rightR false) d.w,                            -- right p
   loadC true (fun _ _ => d.lA ℓ + 2 * d.w + 2) d.w,            -- b
   checkC (d.kindR false) 3 (fun v _ => v == 4),
   checkC (d.leftR false) d.w (fun v R => v == R.r1),
   loadC true (fun _ _ => d.lA ℓ + 3 * d.w + 2) d.w,            -- c
   checkC (d.rightR false) d.w (fun v R => v == R.r1),
   loadC false (fun _ _ => d.lA ℓ) d.w,                         -- f
   loadC false (d.rightR false) d.w,                            -- q
   checkC (d.kindR false) 3 (fun v _ => v == 4),
   loadC true (d.leftR false) d.w,                              -- left q
   loadC false (fun _ _ => d.lA ℓ + d.w + 2) d.w,               -- a
   checkC (d.kindR true) 3 (fun v _ => v == 4),
   checkC (d.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ + 2 * d.w + 2) d.w,           -- b
   checkC (d.rightR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ) d.w,                         -- f
   loadC false (d.rightR false) d.w,                            -- q
   loadC true (d.rightR false) d.w,                             -- right q
   loadC false (fun _ _ => d.lA ℓ + d.w + 2) d.w,               -- a
   checkC (d.kindR true) 3 (fun v _ => v == 4),
   checkC (d.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ + 3 * d.w + 2) d.w,           -- c
   checkC (d.rightR true) d.w (fun v R => v == R.r0)]

/-- CP: the node is `p → q` with `p = ¬b → ¬a` and `q = a → b`. -/
def cpCmds (ℓ : ℕ) : List Cmd :=
  [guardC (fun _ _ => d.lA ℓ + d.w) 2 (· == 2),
   loadC false (fun _ _ => d.lA ℓ) d.w,                         -- f
   checkC (d.kindR false) 3 (fun v _ => v == 4),
   loadC false (d.leftR false) d.w,                             -- p
   checkC (d.kindR false) 3 (fun v _ => v == 4),
   loadC true (d.leftR false) d.w,                              -- left p
   loadC false (fun _ _ => d.lA ℓ + 2 * d.w + 2) d.w,           -- b
   checkC (d.kindR true) 3 (fun v _ => v == 1),
   checkC (d.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ) d.w,                         -- f
   loadC false (d.leftR false) d.w,                             -- p
   loadC true (d.rightR false) d.w,                             -- right p
   loadC false (fun _ _ => d.lA ℓ + d.w + 2) d.w,               -- a
   checkC (d.kindR true) 3 (fun v _ => v == 1),
   checkC (d.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ) d.w,                         -- f
   loadC true (d.rightR false) d.w,                             -- q
   loadC false (fun _ _ => d.lA ℓ + d.w + 2) d.w,               -- a
   checkC (d.kindR true) 3 (fun v _ => v == 4),
   checkC (d.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ + 2 * d.w + 2) d.w,           -- b
   checkC (d.rightR true) d.w (fun v R => v == R.r0)]

/-- Modus ponens from lines `a` (`P`) and `b` (`P → Q`). -/
def mpCmds (ℓ : ℕ) : List Cmd :=
  [guardC (fun _ _ => d.lA ℓ + d.w) 2 (· == 3),
   checkC (fun _ _ => d.lA ℓ + d.w + 2) d.w (fun v _ => decide (v < ℓ)),
   checkC (fun _ _ => d.lA ℓ + 2 * d.w + 2) d.w (fun v _ => decide (v < ℓ)),
   loadC false (fun _ _ => d.lA ℓ + 2 * d.w + 2) d.w,           -- b
   loadC false (fun r0 _ => d.lA r0) d.w,                        -- fptr b
   loadC true (fun _ _ => d.lA ℓ + d.w + 2) d.w,                -- a
   loadC true (fun _ r1 => d.lA r1) d.w,                         -- fptr a
   checkC (d.kindR false) 3 (fun v _ => v == 4),
   checkC (d.leftR false) d.w (fun v R => v == R.r1),
   loadC true (fun _ _ => d.lA ℓ) d.w,                          -- f
   checkC (d.rightR false) d.w (fun v R => v == R.r1)]

theorem sCmds_block (ℓ : ℕ) :
    Block x (d.sCmds ℓ) (d.tag x ℓ = 1 →
      (d.kind x (d.fptr x ℓ) == 4 &&
        d.isImp x (d.left x (d.fptr x ℓ)) (d.fa x ℓ) (d.right x (d.left x (d.fptr x ℓ))) &&
        d.isImp x (d.right x (d.left x (d.fptr x ℓ))) (d.fb x ℓ) (d.fc x ℓ) &&
        d.kind x (d.right x (d.fptr x ℓ)) == 4 &&
        d.isImp x (d.left x (d.right x (d.fptr x ℓ))) (d.fa x ℓ) (d.fb x ℓ) &&
        d.isImp x (d.right x (d.right x (d.fptr x ℓ))) (d.fa x ℓ) (d.fc x ℓ)) = true) := by
  intro R
  simp only [sCmds, execAll_guard, execAll_load, execAll_check, execAll_nil, kindR, leftR,
    rightR, ↓reduceIte, Bool.false_eq_true]
  simp only [isImp, tag, fptr, fa, fb, fc, kind, left, right, lA, Bool.and_eq_true, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not]
  by_cases ht : fld x (d.lineBase + ℓ * d.lineSize + d.w) 2 = 1
  · simp only [ht, true_implies, forall_const, Bool.not_eq_false, beq_iff_eq, iff_true,
      decide_eq_true_eq, Bool.and_eq_true]
    tauto
  · simp [ht]

theorem cpCmds_block (ℓ : ℕ) :
    Block x (d.cpCmds ℓ) (d.tag x ℓ = 2 →
      (d.kind x (d.fptr x ℓ) == 4 && d.kind x (d.left x (d.fptr x ℓ)) == 4 &&
        d.isNeg x (d.left x (d.left x (d.fptr x ℓ))) (d.fb x ℓ) &&
        d.isNeg x (d.right x (d.left x (d.fptr x ℓ))) (d.fa x ℓ) &&
        d.isImp x (d.right x (d.fptr x ℓ)) (d.fa x ℓ) (d.fb x ℓ)) = true) := by
  intro R
  simp only [cpCmds, execAll_guard, execAll_load, execAll_check, execAll_nil, kindR, leftR,
    rightR, ↓reduceIte, Bool.false_eq_true]
  simp only [isImp, isNeg, tag, fptr, fa, fb, kind, left, right, lA, Bool.and_eq_true,
    beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not]
  by_cases ht : fld x (d.lineBase + ℓ * d.lineSize + d.w) 2 = 2
  · simp only [ht, true_implies, forall_const, Bool.not_eq_false, beq_iff_eq, iff_true,
      decide_eq_true_eq, Bool.and_eq_true]
    tauto
  · simp [ht]

theorem mpCmds_block (ℓ : ℕ) :
    Block x (d.mpCmds ℓ) (d.tag x ℓ = 3 →
      (decide (d.fa x ℓ < ℓ) && decide (d.fb x ℓ < ℓ) &&
        d.isImp x (d.fptr x (d.fb x ℓ)) (d.fptr x (d.fa x ℓ)) (d.fptr x ℓ)) = true) := by
  intro R
  simp only [mpCmds, execAll_guard, execAll_load, execAll_check, execAll_nil, kindR, leftR,
    rightR, ↓reduceIte, Bool.false_eq_true]
  simp only [isImp, tag, fptr, fa, fb, kind, left, right, lA, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  rw [Bool.eq_iff_iff]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not]
  by_cases ht : fld x (d.lineBase + ℓ * d.lineSize + d.w) 2 = 3
  · simp only [ht, true_implies, forall_const, Bool.not_eq_false, beq_iff_eq, iff_true,
      decide_eq_true_eq, Bool.and_eq_true]
    tauto
  · simp [ht]

/-- **A line**: its pointer is in the table, and the checks for its tag. -/
def lineCmds (ℓ : ℕ) : List Cmd :=
  d.headCmds ℓ ++ d.kCmds ℓ ++ d.sCmds ℓ ++ d.cpCmds ℓ ++ d.mpCmds ℓ

theorem lineCmds_block (ℓ : ℕ) : Block x (d.lineCmds ℓ) (d.lineOK x ℓ = true) := by
  refine (((((d.headCmds_block x ℓ).append x (d.kCmds_block x ℓ)).append x
    (d.sCmds_block x ℓ)).append x (d.cpCmds_block x ℓ)).append x (d.mpCmds_block x ℓ)).congr x ?_
  have ht : d.tag x ℓ < 2 ^ 2 := fld_lt x (d.lineBase + ℓ * d.lineSize + d.w) 2
  norm_num at ht
  unfold Dims.lineOK
  rcases (by omega : d.tag x ℓ = 0 ∨ d.tag x ℓ = 1 ∨ d.tag x ℓ = 2 ∨ d.tag x ℓ = 3)
    with h | h | h | h <;> simp [h]

/-! ## The target -/

/-- The node at the end of a path (`false` left, `true` right) from the last line's node. -/
def nodeAt (path : List Bool) : ℕ :=
  path.foldl (fun n dir => if dir then d.right x n else d.left x n) (d.fptr x (d.N - 1))

/-- Go to the node at the end of `path`, in register 0. -/
def chaseCmds (path : List Bool) : List Cmd :=
  loadC false (fun _ _ => d.lA (d.N - 1)) d.w ::
    path.map fun dir => loadC false (if dir then d.rightR false else d.leftR false) d.w

theorem execAll_steps (path : List Bool) (rest : List Cmd) (R : Regs) (n : ℕ) :
    execAll x ((path.map fun dir =>
        loadC false (if dir then d.rightR false else d.leftR false) d.w) ++ rest)
      { R with r0 := n } =
    execAll x rest
      { R with r0 := (path.foldl (fun n dir => if dir then d.right x n else d.left x n) n) } := by
  induction path generalizing n with
  | nil => rfl
  | cons dir path ih =>
    rw [List.map_cons, List.cons_append, execAll_load]
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte, leftR]
      exact ih _
    · simp only [↓reduceIte, rightR]
      exact ih _

theorem execAll_chase (path : List Bool) (rest : List Cmd) (R : Regs) :
    execAll x (d.chaseCmds path ++ rest) R = execAll x rest { R with r0 := d.nodeAt x path } := by
  rw [chaseCmds, List.cons_append, execAll_load]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [d.execAll_steps x path rest _ _]
  rfl

/-- The subformula `ψ` sits at the end of `path`. -/
def formCmds : List Bool → Form → List Cmd
  | path, .var k => setG true :: d.chaseCmds path ++
      [checkC (d.kindR false) 3 (fun v _ => v == 0), checkC (d.leftR false) d.w (fun v _ => v == k)]
  | path, .neg f => setG true :: d.chaseCmds path ++
      [checkC (d.kindR false) 3 (fun v _ => v == 1)] ++ formCmds (path ++ [false]) f
  | path, .and f g => setG true :: d.chaseCmds path ++
      [checkC (d.kindR false) 3 (fun v _ => v == 2)] ++ formCmds (path ++ [false]) f ++
        formCmds (path ++ [true]) g
  | path, .or f g => setG true :: d.chaseCmds path ++
      [checkC (d.kindR false) 3 (fun v _ => v == 3)] ++ formCmds (path ++ [false]) f ++
        formCmds (path ++ [true]) g
  | path, .imp f g => setG true :: d.chaseCmds path ++
      [checkC (d.kindR false) 3 (fun v _ => v == 4)] ++ formCmds (path ++ [false]) f ++
        formCmds (path ++ [true]) g

theorem nodeAt_left (path : List Bool) :
    d.nodeAt x (path ++ [false]) = d.left x (d.nodeAt x path) := by
  simp [nodeAt, List.foldl_append]

theorem nodeAt_right (path : List Bool) :
    d.nodeAt x (path ++ [true]) = d.right x (d.nodeAt x path) := by
  simp [nodeAt, List.foldl_append]

theorem formCmds_block : ∀ (ψ : Form) (path : List Bool),
    Block x (d.formCmds path ψ) (d.isForm x ψ (d.nodeAt x path) = true) := by
  intro ψ
  induction ψ with
  | var k =>
    intro path R
    simp only [formCmds, List.cons_append, List.append_assoc, execAll_setG]
    rw [d.execAll_chase]
    simp only [execAll_check, execAll_nil, kindR, leftR, Bool.false_eq_true, ↓reduceIte,
      isForm, kind, left]
    split_ifs <;> simp_all
  | neg f ih =>
    intro path R
    simp only [formCmds, List.cons_append, List.append_assoc, execAll_setG]
    rw [d.execAll_chase, execAll_check]
    simp only [kindR, Bool.false_eq_true, ↓reduceIte, List.nil_append, isForm]
    rw [← d.nodeAt_left x path]
    split_ifs with h
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
      simp [kind, h]
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not] at h
      rw [ih (path ++ [false])]
      simp [kind, h]
  | and f g ihf ihg | or f g ihf ihg | imp f g ihf ihg =>
    intro path R
    simp only [formCmds, List.cons_append, List.append_assoc, execAll_setG]
    rw [d.execAll_chase, execAll_check]
    simp only [kindR, Bool.false_eq_true, ↓reduceIte, List.nil_append, isForm]
    rw [← d.nodeAt_left x path, ← d.nodeAt_right x path]
    split_ifs with h
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
      simp [kind, h]
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not] at h
      have hb := ((ihf (path ++ [false])).append x (ihg (path ++ [true])))
        { R with r0 := d.nodeAt x path, g := true }
      rw [hb]
      simp [kind, h]

/-! ## The whole program -/

/-- **The checker for derivations of `φ`, as a register program.** -/
def encCmds (φ : Form) : List Cmd :=
  (List.range d.M).flatMap d.tableCmds ++ (List.range d.N).flatMap d.lineCmds ++
    (if d.N = 0 then [failC] else d.formCmds [] φ)

/-- **It succeeds exactly when `encCheckFor φ` holds.** -/
theorem encCmds_block (φ : Form) : Block x (d.encCmds φ) (d.encCheckFor x φ = true) := by
  have h1 := Block.flatMap x (List.range d.M) d.tableCmds
    (fun n => (d.kind x n == 0 || (decide (d.kind x n ≤ 4) && decide (d.left x n < n) &&
        decide (d.right x n < n))) = true) fun n _ => d.tableCmds_block x n
  have h2 := Block.flatMap x (List.range d.N) d.lineCmds (fun ℓ => d.lineOK x ℓ = true)
    fun ℓ _ => d.lineCmds_block x ℓ
  have h3 : Block x (if d.N = 0 then [failC] else d.formCmds [] φ)
      (0 < d.N ∧ d.isForm x φ (d.fptr x (d.N - 1)) = true) := by
    split_ifs with hN
    · intro R; simp [hN]
    · exact (d.formCmds_block x φ []).congr x (by simp [nodeAt]; omega)
  refine ((h1.append x h2).append x h3).congr x ?_
  simp [encCheckFor, encCheck, tableOK, List.all_eq_true, and_assoc]

/-! ## Every command fits -/

variable {V : ℕ}

theorem cmdOK_load (r : Bool) (addr : ℕ → ℕ → ℕ) (k : ℕ) (hk : 2 ^ k ≤ V) :
    CmdOK V (loadC r addr k) := by
  refine ⟨hk, fun v hv R R' hR h => ?_⟩
  have hv' : v < 2 ^ k := hv
  simp only [loadC, Option.some.injEq] at h
  subst h
  cases r
  · exact ⟨by simp; omega, hR.2⟩
  · exact ⟨hR.1, by simp; omega⟩

theorem cmdOK_guard (addr : ℕ → ℕ → ℕ) (k : ℕ) (p : ℕ → Bool) (hk : 2 ^ k ≤ V) :
    CmdOK V (guardC addr k p) := by
  refine ⟨hk, fun v _ R R' hR h => ?_⟩
  simp only [guardC, Option.some.injEq] at h
  subst h; exact hR

theorem cmdOK_setG (b : Bool) (hV : 1 ≤ V) : CmdOK V (setG b) := by
  refine ⟨by change 2 ^ 0 ≤ V; simpa using hV, fun v _ R R' hR h => ?_⟩
  simp only [setG, Option.some.injEq] at h
  subst h; exact hR

theorem cmdOK_check (addr : ℕ → ℕ → ℕ) (k : ℕ) (p : ℕ → Regs → Bool) (hk : 2 ^ k ≤ V) :
    CmdOK V (checkC addr k p) := by
  refine ⟨hk, fun v _ R R' hR h => ?_⟩
  simp only [checkC] at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h; exact hR

theorem cmdOK_fail (hV : 1 ≤ V) : CmdOK V failC :=
  ⟨by change 2 ^ 0 ≤ V; simpa using hV, fun _ _ _ _ _ h => by simp [failC] at h⟩

theorem formCmds_ok (h3 : 2 ^ 3 ≤ V) (hw : 2 ^ d.w ≤ V) :
    ∀ (ψ : Form) (path : List Bool), ∀ c ∈ d.formCmds path ψ, CmdOK V c := by
  have hV : 1 ≤ V := le_trans (by norm_num) h3
  have hch : ∀ path, ∀ c ∈ d.chaseCmds path, CmdOK V c := by
    intro path c hc
    simp only [chaseCmds, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨dir, -, rfl⟩
    · exact cmdOK_load _ _ _ hw
    · exact cmdOK_load _ _ _ hw
  intro ψ
  induction ψ with
  | var k =>
    intro path c hc
    simp only [formCmds, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | hc | rfl | rfl
    · exact cmdOK_setG _ hV
    · exact hch _ _ hc
    · exact cmdOK_check _ _ _ h3
    · exact cmdOK_check _ _ _ hw
  | neg f ih =>
    intro path c hc
    simp only [formCmds, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | (hc | rfl) | hc
    · exact cmdOK_setG _ hV
    · exact hch _ _ hc
    · exact cmdOK_check _ _ _ h3
    · exact ih _ _ hc
  | and f g ihf ihg | or f g ihf ihg | imp f g ihf ihg =>
    intro path c hc
    simp only [formCmds, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ((hc | rfl) | hc) | hc
    · exact cmdOK_setG _ hV
    · exact hch _ _ hc
    · exact cmdOK_check _ _ _ h3
    · exact ihf _ _ hc
    · exact ihg _ _ hc

theorem encCmds_ok (hw3 : 3 ≤ d.w) (φ : Form) : ∀ c ∈ d.encCmds φ, CmdOK (2 ^ d.w) c := by
  have hw : 2 ^ d.w ≤ 2 ^ d.w := le_rfl
  have h3 : 2 ^ 3 ≤ 2 ^ d.w := Nat.pow_le_pow_right (by norm_num) hw3
  have h2 : 2 ^ 2 ≤ 2 ^ d.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hV : 1 ≤ 2 ^ d.w := Nat.one_le_two_pow
  intro c hc
  simp only [encCmds, List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (⟨n, -, hc⟩ | ⟨ℓ, -, hc⟩) | hc
  · simp only [tableCmds, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact cmdOK_guard _ _ _ h3
    · exact cmdOK_check _ _ _ h3
    · exact cmdOK_check _ _ _ hw
    · exact cmdOK_check _ _ _ hw
  · simp only [lineCmds, headCmds, kCmds, sCmds, cpCmds, mpCmds, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ((((rfl | rfl) | hc) | hc) | hc) | hc <;>
    first
    | exact cmdOK_setG _ hV
    | exact cmdOK_check _ _ _ hw
    | (rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;>
      first
      | exact cmdOK_guard _ _ _ h2
      | exact cmdOK_load _ _ _ hw
      | exact cmdOK_check _ _ _ h3
      | exact cmdOK_check _ _ _ hw)
  · split_ifs at hc
    · simp only [List.mem_singleton] at hc; subst hc; exact cmdOK_fail hV
    · exact d.formCmds_ok h3 hw φ [] c hc

/-! ## The branching program -/

/-- **The branching program for derivations of `φ`**: layered, read-many, `2 · 2^(3w) + 1` nodes
per level, a level per bit read (and one more per command). -/
def encProgram (φ : Form) : Program := RegProg.toProgram (2 ^ d.w) (d.encCmds φ)

/-- **The branching program computes `encCheckFor φ`**: it ends in the sink 1 exactly on the
encodings of derivations of `φ`. -/
theorem encProgram_eval (hw3 : 3 ≤ d.w) (φ : Form) (xs : List Bool) :
    (d.encProgram φ).eval xs = if d.encCheckFor (fun n => xs.getD n false) φ then 1 else 0 := by
  rw [encProgram, RegProg.eval_toProgram _ (Nat.two_pow_pos _) (d.encCmds_ok hw3 φ),
    Bool.eq_iff_iff.2 (d.encCmds_block (fun n => xs.getD n false) φ ⟨0, 0, false⟩)]

end Dims

end Ant
