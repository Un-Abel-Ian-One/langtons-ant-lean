import Lpl.EncProg
import Lpl.CmdAnt
import Lpl.Ulrich

/-!
# The ant checks derivations from a single axiom

A derivation from one axiom `ax` (rules: substitution into the axiom, and modus ponens) is
encoded in bits as in `Lpl/DerivEncoding.lean`: a **node table** (a DAG of formula nodes,
reused as it is) and `N` **lines**. Line `ℓ` has a pointer to its formula's node, a tag (1 bit)
and fields:

* tag 0, an **instance of the axiom**: field `v` points to the node substituted for the axiom's
  variable `v`. The check chases every position of the axiom's pattern from the line's node: an
  inner position must have the pattern's connective, and a variable's position must be exactly
  the node in that variable's field. Equal pointers mean equal formulas, so a variable that
  occurs twice gets the same formula twice.
* tag 1, **modus ponens** from lines `a` (field 0, holding `P`) and `b` (field 1, holding
  `P → Q`), both earlier.

**`encCheckFor_derivable`**: if the check passes and the last line holds `φ`, then `φ` follows
from `ax` (`Ulrich.Derivable`). The check is written as a register program (`encCmds`, proved
equal to the check by `encCmds_block`), so the generic compiler of `Lpl/CmdAnt.lean` turns it into
an ant layout: **`single_ant_decides`**: the ant ends on the head of sink 1 exactly when its input
encodes a derivation of `φ` from `ax`.

For Ulrich's `u4` (`Lpl/Ulrich.lean`): **`u4_ant_accepts`**, the ant accepts a three-line
derivation of the second formula of u4's chain, and **`u4_ant_never_id`**: no input, at any
width, makes the ant accept a derivation of `p → p` from u4.
-/

-- the line blocks share one simp set; not every lemma in it is used by every block
set_option linter.unusedSimpArgs false

namespace Ant
namespace Single

open RegProg

/-- Sizes: `w`-bit fields, `M` nodes, `N` lines, `k` axiom variables. -/
structure SDims where
  w : ℕ
  M : ℕ
  N : ℕ
  k : ℕ

namespace SDims

variable (d : SDims) (x : ℕ → Bool)

/-- The node table, exactly as in `Lpl/DerivEncoding.lean`. -/
def nd : Dims := ⟨d.w, d.M, d.N⟩

@[simp] theorem nd_w : d.nd.w = d.w := rfl
@[simp] theorem nd_M : d.nd.M = d.M := rfl

/-- Fields per line: at least two (for modus ponens). -/
def nf : ℕ := max d.k 2

/-- Bits per line: formula pointer, tag, `nf` fields. -/
def lineSize : ℕ := d.w + 1 + d.nf * d.w

/-- Where line `ℓ` starts. -/
def lA (ℓ : ℕ) : ℕ := d.nd.lineBase + ℓ * d.lineSize

def fptr (ℓ : ℕ) : ℕ := fld x (d.lA ℓ) d.w
def tag (ℓ : ℕ) : ℕ := fld x (d.lA ℓ + d.w) 1
/-- Field `i` of line `ℓ`. -/
def field (ℓ i : ℕ) : ℕ := fld x (d.lA ℓ + d.w + 1 + i * d.w) d.w

/-- Node `n` is an instance of the pattern, variable `v` being the node `σ v`. -/
def instOK (σ : ℕ → ℕ) : Form → ℕ → Bool
  | .var v, n => σ v == n
  | .neg f, n => d.nd.kind x n == 1 && instOK σ f (d.nd.left x n)
  | .and f g, n => d.nd.kind x n == 2 && instOK σ f (d.nd.left x n) && instOK σ g (d.nd.right x n)
  | .or f g, n => d.nd.kind x n == 3 && instOK σ f (d.nd.left x n) && instOK σ g (d.nd.right x n)
  | .imp f g, n => d.nd.kind x n == 4 && instOK σ f (d.nd.left x n) && instOK σ g (d.nd.right x n)

/-- Line `ℓ` is justified. -/
def lineOK (ax : Form) (ℓ : ℕ) : Bool :=
  decide (d.fptr x ℓ < d.M) &&
    if d.tag x ℓ = 0 then d.instOK x (d.field x ℓ) ax (d.fptr x ℓ)
    else decide (d.field x ℓ 0 < ℓ) && decide (d.field x ℓ 1 < ℓ) &&
      d.nd.isImp x (d.fptr x (d.field x ℓ 1)) (d.fptr x (d.field x ℓ 0)) (d.fptr x ℓ)

/-- **The checker.** -/
def encCheck (ax : Form) : Bool := d.nd.tableOK x && (List.range d.N).all (d.lineOK x ax)

/-- **A derivation of `φ` from `ax`**: checked, at least one line, the last line holds `φ`. -/
def encCheckFor (ax φ : Form) : Bool :=
  d.encCheck x ax && decide (0 < d.N) && d.nd.isForm x φ (d.fptr x (d.N - 1))

/-! ## Soundness -/

theorem form_two {n : ℕ} (hk : d.nd.kind x n = 2) (hl : d.nd.left x n < n)
    (hr : d.nd.right x n < n) :
    d.nd.form x n = .and (d.nd.form x (d.nd.left x n)) (d.nd.form x (d.nd.right x n)) :=
  d.nd.form_two x hk hl hr

/-- **An instance check decodes to a substitution instance.** -/
theorem form_of_instOK (ht : d.nd.tableOK x = true) (σ : ℕ → ℕ) :
    ∀ (P : Form) (n : ℕ), n < d.M → d.instOK x σ P n = true →
      d.nd.form x n = P.subst (fun v => d.nd.form x (σ v)) := by
  intro P
  induction P with
  | var v =>
    intro n _ h
    simp only [instOK, beq_iff_eq] at h
    simp [← h, Form.subst]
  | neg f ih =>
    intro n hn h
    simp only [instOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, hl, hr⟩ := d.nd.table_below x ht hn (by omega)
    rw [d.nd.form_neg x h.1 hl hr, ih _ (by omega) h.2]; rfl
  | and f g ihf ihg =>
    intro n hn h
    simp only [instOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, hl, hr⟩ := d.nd.table_below x ht hn (by omega)
    rw [d.nd.form_two x h.1.1 hl hr, ihf _ (by omega) h.1.2, ihg _ (by omega) h.2]; rfl
  | or f g ihf ihg =>
    intro n hn h
    simp only [instOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, hl, hr⟩ := d.nd.table_below x ht hn (by omega)
    rw [d.nd.form_three x h.1.1 hl hr, ihf _ (by omega) h.1.2, ihg _ (by omega) h.2]; rfl
  | imp f g ihf ihg =>
    intro n hn h
    simp only [instOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, hl, hr⟩ := d.nd.table_below x ht hn (by omega)
    rw [d.nd.form_imp x h.1.1 hl hr, ihf _ (by omega) h.1.2, ihg _ (by omega) h.2]; rfl

/-- **Every line of a checked encoding is derivable from the axiom.** -/
theorem lines_derivable {ax : Form} (h : d.encCheck x ax = true) :
    ∀ ℓ, ℓ < d.N → Ulrich.Derivable ax (d.nd.form x (d.fptr x ℓ)) := by
  simp only [encCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨ht, hl⟩ := h
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro hℓ
    have h := hl ℓ hℓ
    simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hf, h⟩ := h
    split_ifs at h with htag
    · rw [d.form_of_instOK x ht _ ax _ hf h]
      exact Ulrich.Derivable.inst _
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ha, hb⟩, hi⟩ := h
      have hb' := hl _ (by omega : d.field x ℓ 1 < d.N)
      simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq] at hb'
      obtain ⟨hfb, -⟩ := hb'
      obtain ⟨he, -, -⟩ := d.nd.form_of_isImp x ht hfb hi
      have h1 := ih _ ha (by omega)
      have h2 := ih _ hb (by omega)
      rw [he] at h2
      exact Ulrich.Derivable.mp h1 h2

/-- **What the check for `φ` accepts is a derivation of `φ` from the axiom.** -/
theorem encCheckFor_derivable {ax φ : Form} (h : d.encCheckFor x ax φ = true) :
    Ulrich.Derivable ax φ := by
  simp only [encCheckFor, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hN⟩, hφ⟩ := h
  have hl := d.lines_derivable x hc (d.N - 1) (by omega)
  have hc' := hc
  simp only [encCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc'
  have hf := hc'.2 (d.N - 1) (by omega)
  simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq] at hf
  rwa [d.nd.form_of_isForm x hc'.1 φ _ hf.1 hφ] at hl

/-! ## The checker as a register program -/

/-- The node at the end of `path` from line `ℓ`'s node. -/
def nodeAt (ℓ : ℕ) (path : List Bool) : ℕ :=
  path.foldl (fun n dir => if dir then d.nd.right x n else d.nd.left x n) (d.fptr x ℓ)

/-- Go to the node at the end of `path` from line `ℓ`'s node, in register 0. -/
def chaseCmds (ℓ : ℕ) (path : List Bool) : List Cmd :=
  loadC false (fun _ _ => d.lA ℓ) d.w ::
    path.map fun dir => loadC false (if dir then d.nd.rightR false else d.nd.leftR false) d.w

theorem execAll_chase (ℓ : ℕ) (path : List Bool) (rest : List Cmd) (R : Regs) :
    execAll x (d.chaseCmds ℓ path ++ rest) R =
      execAll x rest { R with r0 := d.nodeAt x ℓ path } := by
  rw [chaseCmds, List.cons_append, execAll_load]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact d.nd.execAll_steps x path rest R _

theorem nodeAt_left (ℓ : ℕ) (path : List Bool) :
    d.nodeAt x ℓ (path ++ [false]) = d.nd.left x (d.nodeAt x ℓ path) := by
  simp [nodeAt, List.foldl_append]

theorem nodeAt_right (ℓ : ℕ) (path : List Bool) :
    d.nodeAt x ℓ (path ++ [true]) = d.nd.right x (d.nodeAt x ℓ path) := by
  simp [nodeAt, List.foldl_append]

/-- Set the guard to "line `ℓ` has tag `t`". -/
def tagG (ℓ t : ℕ) : Cmd := guardC (fun _ _ => d.lA ℓ + d.w) 1 (· == t)

/-- Under "tag 0": the node at the end of `path` is an instance of the pattern `P`. -/
def instCmds (ℓ : ℕ) : List Bool → Form → List Cmd
  | path, .var v => d.tagG ℓ 0 :: d.chaseCmds ℓ path ++
      [checkC (fun _ _ => d.lA ℓ + d.w + 1 + v * d.w) d.w (fun val R => val == R.r0)]
  | path, .neg f => d.tagG ℓ 0 :: d.chaseCmds ℓ path ++
      [checkC (d.nd.kindR false) 3 (fun v _ => v == 1)] ++ instCmds ℓ (path ++ [false]) f
  | path, .and f g => d.tagG ℓ 0 :: d.chaseCmds ℓ path ++
      [checkC (d.nd.kindR false) 3 (fun v _ => v == 2)] ++ instCmds ℓ (path ++ [false]) f ++
        instCmds ℓ (path ++ [true]) g
  | path, .or f g => d.tagG ℓ 0 :: d.chaseCmds ℓ path ++
      [checkC (d.nd.kindR false) 3 (fun v _ => v == 3)] ++ instCmds ℓ (path ++ [false]) f ++
        instCmds ℓ (path ++ [true]) g
  | path, .imp f g => d.tagG ℓ 0 :: d.chaseCmds ℓ path ++
      [checkC (d.nd.kindR false) 3 (fun v _ => v == 4)] ++ instCmds ℓ (path ++ [false]) f ++
        instCmds ℓ (path ++ [true]) g

theorem instCmds_block (ℓ : ℕ) : ∀ (P : Form) (path : List Bool),
    Block x (d.instCmds ℓ path P)
      (d.tag x ℓ = 0 → d.instOK x (d.field x ℓ) P (d.nodeAt x ℓ path) = true) := by
  intro P
  induction P with
  | var v =>
    intro path R
    simp only [instCmds, tagG, List.cons_append, execAll_guard]
    rw [d.execAll_chase]
    simp only [execAll_check, execAll_nil, instOK, tag, field]
    split_ifs with h <;> simp_all
  | neg f ih =>
    intro path R
    simp only [instCmds, tagG, List.cons_append, List.append_assoc, execAll_guard]
    rw [d.execAll_chase, execAll_check]
    simp only [Dims.kindR, Bool.false_eq_true, ↓reduceIte, List.nil_append, instOK]
    rw [← d.nodeAt_left x ℓ path]
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
      simp [tag, Dims.kind, h]
    · rw [ih (path ++ [false])]
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, not_and,
        not_not] at h
      by_cases ht : fld x (d.lA ℓ + d.w) 1 = 0
      · simp [tag, Dims.kind, ht, h ht]
      · simp [tag, ht]
  | and f g ihf ihg | or f g ihf ihg | imp f g ihf ihg =>
    intro path R
    simp only [instCmds, tagG, List.cons_append, List.append_assoc, execAll_guard]
    rw [d.execAll_chase, execAll_check]
    simp only [Dims.kindR, Bool.false_eq_true, ↓reduceIte, List.nil_append, instOK]
    rw [← d.nodeAt_left x ℓ path, ← d.nodeAt_right x ℓ path]
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
      simp [tag, Dims.kind, h]
    · rw [((ihf (path ++ [false])).append x (ihg (path ++ [true]))) _]
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, not_and,
        not_not] at h
      by_cases ht : fld x (d.lA ℓ + d.w) 1 = 0
      · simp [tag, Dims.kind, ht, h ht, and_assoc]
      · simp [tag, ht]

/-- Under "tag 1": modus ponens from lines `a` (field 0) and `b` (field 1). -/
def mpCmds (ℓ : ℕ) : List Cmd :=
  [d.tagG ℓ 1,
   checkC (fun _ _ => d.lA ℓ + d.w + 1) d.w (fun v _ => decide (v < ℓ)),
   checkC (fun _ _ => d.lA ℓ + d.w + 1 + d.w) d.w (fun v _ => decide (v < ℓ)),
   loadC true (fun _ _ => d.lA ℓ + d.w + 1 + d.w) d.w,
   loadC true (fun _ r1 => d.lA r1) d.w,
   checkC (d.nd.kindR true) 3 (fun v _ => v == 4),
   loadC false (fun _ _ => d.lA ℓ + d.w + 1) d.w,
   loadC false (fun r0 _ => d.lA r0) d.w,
   checkC (d.nd.leftR true) d.w (fun v R => v == R.r0),
   loadC false (fun _ _ => d.lA ℓ) d.w,
   checkC (d.nd.rightR true) d.w (fun v R => v == R.r0)]

theorem mpCmds_block (ℓ : ℕ) :
    Block x (d.mpCmds ℓ) (d.tag x ℓ = 1 →
      (decide (d.field x ℓ 0 < ℓ) && decide (d.field x ℓ 1 < ℓ) &&
        d.nd.isImp x (d.fptr x (d.field x ℓ 1)) (d.fptr x (d.field x ℓ 0)) (d.fptr x ℓ)) =
          true) := by
  intro R
  simp only [mpCmds, tagG, execAll_guard, execAll_load, execAll_check, execAll_nil, Dims.kindR,
    Dims.leftR, Dims.rightR, ↓reduceIte, Bool.false_eq_true]
  simp only [Dims.isImp, tag, fptr, field, Dims.kind, Dims.left, Dims.right, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, zero_mul, add_zero, one_mul]
  rw [Bool.eq_iff_iff]
  simp only [isSome_ite_none, Option.isSome_some, and_true, beq_iff_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_not]
  by_cases ht : fld x (d.lA ℓ + d.w) 1 = 1
  · simp only [ht, true_implies, forall_const, Bool.not_eq_false, beq_iff_eq, iff_true,
      decide_eq_true_eq, Bool.and_eq_true]
    tauto
  · simp [ht]

/-- The line's pointer is in the table. -/
def headCmds (ℓ : ℕ) : List Cmd :=
  [setG true, checkC (fun _ _ => d.lA ℓ) d.w (fun v _ => decide (v < d.M))]

theorem headCmds_block (ℓ : ℕ) : Block x (d.headCmds ℓ) (d.fptr x ℓ < d.M) := by
  intro R
  simp [headCmds, fptr]

/-- **A line.** -/
def lineCmds (ax : Form) (ℓ : ℕ) : List Cmd :=
  d.headCmds ℓ ++ d.instCmds ℓ [] ax ++ d.mpCmds ℓ

theorem lineCmds_block (ax : Form) (ℓ : ℕ) :
    Block x (d.lineCmds ax ℓ) (d.lineOK x ax ℓ = true) := by
  refine (((d.headCmds_block x ℓ).append x (d.instCmds_block x ℓ ax [])).append x
    (d.mpCmds_block x ℓ)).congr x ?_
  have ht : d.tag x ℓ < 2 ^ 1 := fld_lt x (d.lA ℓ + d.w) 1
  have h0 : d.nodeAt x ℓ [] = d.fptr x ℓ := rfl
  rw [h0]
  unfold lineOK
  rcases (by omega : d.tag x ℓ = 0 ∨ d.tag x ℓ = 1) with h | h <;> simp [h]

/-! ## The target -/

/-- The subformula `ψ` sits at the end of `path` from the last line's node. -/
def formCmds : List Bool → Form → List Cmd
  | path, .var k => setG true :: d.chaseCmds (d.N - 1) path ++
      [checkC (d.nd.kindR false) 3 (fun v _ => v == 0),
       checkC (d.nd.leftR false) d.w (fun v _ => v == k)]
  | path, .neg f => setG true :: d.chaseCmds (d.N - 1) path ++
      [checkC (d.nd.kindR false) 3 (fun v _ => v == 1)] ++ formCmds (path ++ [false]) f
  | path, .and f g => setG true :: d.chaseCmds (d.N - 1) path ++
      [checkC (d.nd.kindR false) 3 (fun v _ => v == 2)] ++ formCmds (path ++ [false]) f ++
        formCmds (path ++ [true]) g
  | path, .or f g => setG true :: d.chaseCmds (d.N - 1) path ++
      [checkC (d.nd.kindR false) 3 (fun v _ => v == 3)] ++ formCmds (path ++ [false]) f ++
        formCmds (path ++ [true]) g
  | path, .imp f g => setG true :: d.chaseCmds (d.N - 1) path ++
      [checkC (d.nd.kindR false) 3 (fun v _ => v == 4)] ++ formCmds (path ++ [false]) f ++
        formCmds (path ++ [true]) g

theorem formCmds_block : ∀ (ψ : Form) (path : List Bool),
    Block x (d.formCmds path ψ) (d.nd.isForm x ψ (d.nodeAt x (d.N - 1) path) = true) := by
  intro ψ
  induction ψ with
  | var k =>
    intro path R
    simp only [formCmds, List.cons_append, List.append_assoc, execAll_setG]
    rw [d.execAll_chase]
    simp only [execAll_check, execAll_nil, Dims.kindR, Dims.leftR, Bool.false_eq_true,
      ↓reduceIte, Dims.isForm, Dims.kind, Dims.left]
    split_ifs <;> simp_all
  | neg f ih =>
    intro path R
    simp only [formCmds, List.cons_append, List.append_assoc, execAll_setG]
    rw [d.execAll_chase, execAll_check]
    simp only [Dims.kindR, Bool.false_eq_true, ↓reduceIte, List.nil_append, Dims.isForm]
    rw [← d.nodeAt_left x _ path]
    split_ifs with h
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
      simp [Dims.kind, h]
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not] at h
      rw [ih (path ++ [false])]
      simp [Dims.kind, h]
  | and f g ihf ihg | or f g ihf ihg | imp f g ihf ihg =>
    intro path R
    simp only [formCmds, List.cons_append, List.append_assoc, execAll_setG]
    rw [d.execAll_chase, execAll_check]
    simp only [Dims.kindR, Bool.false_eq_true, ↓reduceIte, List.nil_append, Dims.isForm]
    rw [← d.nodeAt_left x _ path, ← d.nodeAt_right x _ path]
    split_ifs with h
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
      simp [Dims.kind, h]
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not] at h
      rw [((ihf (path ++ [false])).append x (ihg (path ++ [true]))) _]
      simp [Dims.kind, h]

/-! ## The whole program -/

/-- **The checker for derivations of `φ` from `ax`, as a register program.** -/
def encCmds (ax φ : Form) : List Cmd :=
  (List.range d.M).flatMap d.nd.tableCmds ++ (List.range d.N).flatMap (d.lineCmds ax) ++
    (if d.N = 0 then [failC] else d.formCmds [] φ)

theorem encCmds_block (ax φ : Form) :
    Block x (d.encCmds ax φ) (d.encCheckFor x ax φ = true) := by
  have h1 := Block.flatMap x (List.range d.M) d.nd.tableCmds
    (fun n => (d.nd.kind x n == 0 || (decide (d.nd.kind x n ≤ 4) && decide (d.nd.left x n < n) &&
        decide (d.nd.right x n < n))) = true) fun n _ => d.nd.tableCmds_block x n
  have h2 := Block.flatMap x (List.range d.N) (d.lineCmds ax) (fun ℓ => d.lineOK x ax ℓ = true)
    fun ℓ _ => d.lineCmds_block x ax ℓ
  have h3 : Block x (if d.N = 0 then [failC] else d.formCmds [] φ)
      (0 < d.N ∧ d.nd.isForm x φ (d.fptr x (d.N - 1)) = true) := by
    split_ifs with hN
    · intro R; simp [hN]
    · exact (d.formCmds_block x φ []).congr x (by simp [nodeAt]; omega)
  refine ((h1.append x h2).append x h3).congr x ?_
  simp [encCheckFor, encCheck, Dims.tableOK, List.all_eq_true, and_assoc, nd]

/-! ## Every command fits -/

variable {V : ℕ}

theorem chaseCmds_ok (hw : 2 ^ d.w ≤ V) (ℓ : ℕ) (path : List Bool) :
    ∀ c ∈ d.chaseCmds ℓ path, CmdOK V c := by
  intro c hc
  simp only [chaseCmds, List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | ⟨dir, -, rfl⟩
  · exact Dims.cmdOK_load _ _ _ hw
  · exact Dims.cmdOK_load _ _ _ hw

theorem instCmds_ok (h3 : 2 ^ 3 ≤ V) (hw : 2 ^ d.w ≤ V) (ℓ : ℕ) :
    ∀ (P : Form) (path : List Bool), ∀ c ∈ d.instCmds ℓ path P, CmdOK V c := by
  have h1 : 2 ^ 1 ≤ V := le_trans (by norm_num) h3
  intro P
  induction P with
  | var v =>
    intro path c hc
    simp only [instCmds, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | hc | rfl
    · exact Dims.cmdOK_guard _ _ _ h1
    · exact d.chaseCmds_ok hw _ _ _ hc
    · exact Dims.cmdOK_check _ _ _ hw
  | neg f ih =>
    intro path c hc
    simp only [instCmds, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | (hc | rfl) | hc
    · exact Dims.cmdOK_guard _ _ _ h1
    · exact d.chaseCmds_ok hw _ _ _ hc
    · exact Dims.cmdOK_check _ _ _ h3
    · exact ih _ _ hc
  | and f g ihf ihg | or f g ihf ihg | imp f g ihf ihg =>
    intro path c hc
    simp only [instCmds, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ((hc | rfl) | hc) | hc
    · exact Dims.cmdOK_guard _ _ _ h1
    · exact d.chaseCmds_ok hw _ _ _ hc
    · exact Dims.cmdOK_check _ _ _ h3
    · exact ihf _ _ hc
    · exact ihg _ _ hc

theorem formCmds_ok (h3 : 2 ^ 3 ≤ V) (hw : 2 ^ d.w ≤ V) :
    ∀ (ψ : Form) (path : List Bool), ∀ c ∈ d.formCmds path ψ, CmdOK V c := by
  have hV : 1 ≤ V := le_trans (by norm_num) h3
  intro ψ
  induction ψ with
  | var k =>
    intro path c hc
    simp only [formCmds, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | hc | rfl | rfl
    · exact Dims.cmdOK_setG _ hV
    · exact d.chaseCmds_ok hw _ _ _ hc
    · exact Dims.cmdOK_check _ _ _ h3
    · exact Dims.cmdOK_check _ _ _ hw
  | neg f ih =>
    intro path c hc
    simp only [formCmds, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | (hc | rfl) | hc
    · exact Dims.cmdOK_setG _ hV
    · exact d.chaseCmds_ok hw _ _ _ hc
    · exact Dims.cmdOK_check _ _ _ h3
    · exact ih _ _ hc
  | and f g ihf ihg | or f g ihf ihg | imp f g ihf ihg =>
    intro path c hc
    simp only [formCmds, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ((hc | rfl) | hc) | hc
    · exact Dims.cmdOK_setG _ hV
    · exact d.chaseCmds_ok hw _ _ _ hc
    · exact Dims.cmdOK_check _ _ _ h3
    · exact ihf _ _ hc
    · exact ihg _ _ hc

theorem encCmds_ok (hw3 : 3 ≤ d.w) (ax φ : Form) : ∀ c ∈ d.encCmds ax φ, CmdOK (2 ^ d.w) c := by
  have hw : 2 ^ d.w ≤ 2 ^ d.w := le_rfl
  have h3 : 2 ^ 3 ≤ 2 ^ d.w := Nat.pow_le_pow_right (by norm_num) hw3
  have h1 : 2 ^ 1 ≤ 2 ^ d.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hV : 1 ≤ 2 ^ d.w := Nat.one_le_two_pow
  intro c hc
  simp only [encCmds, List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (⟨n, -, hc⟩ | ⟨ℓ, -, hc⟩) | hc
  · simp only [Dims.tableCmds, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact Dims.cmdOK_guard _ _ _ h3
    · exact Dims.cmdOK_check _ _ _ h3
    · exact Dims.cmdOK_check _ _ _ hw
    · exact Dims.cmdOK_check _ _ _ hw
  · simp only [lineCmds, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · simp only [headCmds, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Dims.cmdOK_setG _ hV
      · exact Dims.cmdOK_check _ _ _ hw
    · exact d.instCmds_ok h3 hw ℓ ax [] c hc
    · simp only [mpCmds, tagG, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Dims.cmdOK_guard _ _ _ h1
      · exact Dims.cmdOK_check _ _ _ hw
      · exact Dims.cmdOK_check _ _ _ hw
      · exact Dims.cmdOK_load _ _ _ hw
      · exact Dims.cmdOK_load _ _ _ hw
      · exact Dims.cmdOK_check _ _ _ h3
      · exact Dims.cmdOK_load _ _ _ hw
      · exact Dims.cmdOK_load _ _ _ hw
      · exact Dims.cmdOK_check _ _ _ hw
      · exact Dims.cmdOK_load _ _ _ hw
      · exact Dims.cmdOK_check _ _ _ hw
  · split_ifs at hc
    · simp only [List.mem_singleton] at hc; subst hc; exact Dims.cmdOK_fail hV
    · exact d.formCmds_ok h3 hw φ [] c hc

/-! ## The ant -/

/-- The ant's state after its run on the layout for derivations of `φ` from `ax`. -/
def antEnd (ax φ : Form) (xs : List Bool) : State := cmdEnd (2 ^ d.w) (d.encCmds ax φ) xs

/-- The head the ant leaves sink `s` as. -/
def sinkOut (ax φ : Form) (s : ℕ) : Motion := cmdSinkOut (2 ^ d.w) (d.encCmds ax φ) s

/-- **The ant decides derivations from a single axiom**: it ends on the head of sink 1 exactly
when its input encodes a derivation of `φ` from `ax`. -/
theorem single_ant_decides (hw3 : 3 ≤ d.w) (ax φ : Form) (xs : List Bool) :
    (d.antEnd ax φ xs).pos = (d.sinkOut ax φ 1).trans ↔
      d.encCheckFor (fun n => xs.getD n false) ax φ = true := by
  rw [antEnd, sinkOut, cmd_decides (Nat.two_pow_pos _) (d.encCmds_ok hw3 ax φ)]
  exact d.encCmds_block (fun n => xs.getD n false) ax φ ⟨0, 0, false⟩

/-- **Soundness, for the ant**: what the ant accepts follows from the axiom. -/
theorem single_ant_sound (hw3 : 3 ≤ d.w) {ax φ : Form} {xs : List Bool}
    (h : (d.antEnd ax φ xs).pos = (d.sinkOut ax φ 1).trans) : Ulrich.Derivable ax φ :=
  d.encCheckFor_derivable _ ((d.single_ant_decides hw3 ax φ xs).1 h)

end SDims

/-! ## Ulrich's u4 -/

/-- **The ant never accepts a derivation of `p → p` from u4**, at any width, on any input. -/
theorem u4_ant_never_id (d : SDims) (hw3 : 3 ≤ d.w) (xs : List Bool) :
    (d.antEnd Ulrich.u4 (.imp (.var 0) (.var 0)) xs).pos ≠
      (d.sinkOut Ulrich.u4 (.imp (.var 0) (.var 0)) 1).trans :=
  fun h => Ulrich.not_derivable_id _ (d.single_ant_sound hw3 h)

/-- The second formula of u4's chain, `(p → (((q → (p → r)) → (q → r)) → s)) → (p → s)`: u4
applied to u4 by condensed detachment. -/
def u4Next : Form :=
  .imp (.imp (.var 0) (.imp (.imp (.imp (.var 1) (.imp (.var 0) (.var 2)))
      (.imp (.var 1) (.var 2))) (.var 3))) (.imp (.var 0) (.var 3))

/-- A three-line derivation of `u4Next` from u4 (two instances of u4, then modus ponens), as
bits: 17 nodes and 3 lines of 5-bit fields, 299 bits (generated by a short script from the
unifier; any correct encoding would do). -/
def u4Dims : SDims := ⟨5, 17, 3, 4⟩

def u4Bits : List Bool :=
  [false, false, false, false, false, true, false, false, false, false, false, false, false, false,
   false, false, true, false, false, false, false, false, false, false, false, false, false, false,
   true, false, false, false, false, false, true, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, true, false,
   true, false, false, false, true, true, false, false, false, false, false, false, false, true,
   false, false, false, false, false, false, false, false, false, false, true, true, true, false,
   false, false, true, false, true, false, false, false, false, true, true, false, false, false,
   false, false, true, true, false, false, false, false, true, true, false, false, false, false,
   true, false, true, false, false, false, false, true, true, true, true, false, false, false,
   false, false, true, false, false, false, true, false, false, true, false, false, true, false,
   false, true, false, false, false, false, true, true, false, false, false, false, false, false,
   false, false, false, false, true, true, false, false, true, false, true, true, false, true,
   false, false, false, true, true, true, false, false, false, false, false, true, true, false,
   false, false, true, true, true, false, false, false, true, true, false, true, false, false,
   false, true, true, false, true, true, false, false, true, true, true, false, false, false, true,
   false, true, false, true, false, true, true, true, true, false, false, true, false, true, false,
   false, false, false, false, false, false, true, false, false, false, false, true, true, false,
   false, false, true, false, true, false, false, false, false, false, false, true, false, false,
   true, false, false, false, true, true, false, false, false, true, false, false, true, false,
   true, true, false, true, false, true, true, true, true, false, true, false, false, false, false,
   false, true, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false]

/-- The encoding passes the check (by the kernel). -/
theorem u4Bits_check :
    u4Dims.encCheckFor (fun n => u4Bits.getD n false) Ulrich.u4 u4Next = true := by
  decide

/-- **The ant accepts the derivation**: on this input the ant ends on the head of sink 1. -/
theorem u4_ant_accepts :
    (u4Dims.antEnd Ulrich.u4 u4Next u4Bits).pos = (u4Dims.sinkOut Ulrich.u4 u4Next 1).trans :=
  (u4Dims.single_ant_decides (by decide) Ulrich.u4 u4Next u4Bits).2 u4Bits_check

end Single
end Ant
