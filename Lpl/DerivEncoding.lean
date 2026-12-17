import Lpl.Hilbert

/-!
# Derivations as bits: a checker made of pointer comparisons

`checkDeriv` compares formulas as trees. A branching program reads bits, one at a time, so here a
derivation is encoded in fixed-width fields where every comparison it needs is a comparison of
two fields, after a few pointer lookups:

* a **node table** of `M` nodes: node `n` has a kind (3 bits: 0 variable, 1 `¬`, 2 `∧`, 3 `∨`,
  4 `→`) and two `w`-bit fields, its children's addresses (or the variable's index); the table is
  a DAG, children before parents;
* `N` **lines**: line `ℓ` has a `w`-bit pointer to its formula's node, a tag (2 bits: K, S, CP, or
  modus ponens) and three `w`-bit fields: the nodes substituted for `A, B, C`, or the lines `i`,
  `j` of modus ponens.

**`encCheck`** asks that every child is below its node, and that each line is justified: an axiom
line's node has the schema's shape around the substituted nodes (K: the node is `a → x` and `x`
is `b → a`), a modus ponens line's `j`-th line points to `→` with children the pointers of line
`i` and of this line. Equal pointers mean equal formulas, so this is sound without asking that
each formula be stored only once (that matters only for completeness: an encoding storing each
formula once has every needed equality as a pointer equality).

**`encCheck_checkDeriv`**: the decoded derivation passes `checkDeriv`; **`encCheck_provable`**:
every line's formula is provable. **`encCheckFor φ`** also asks that the last line hold the given
formula `φ` (`isForm`: a fixed chain of lookups along `φ`), and **`encCheckFor_provable`**: then
`φ` is provable.
-/

namespace Ant

/-! ## Fields -/

/-- The number in bits `o, o + 1, …, o + k - 1` (least significant first). -/
def fld (x : ℕ → Bool) (o : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if x o then 1 else 0) + 2 * fld x (o + 1) k

/-- The sizes: `w`-bit fields, `M` nodes, `N` lines. -/
structure Dims where
  w : ℕ
  M : ℕ
  N : ℕ

namespace Dims

variable (d : Dims) (x : ℕ → Bool)

/-- Bits per node: kind (3) and two fields. -/
def nodeSize : ℕ := 3 + 2 * d.w

/-- Bits per line: formula pointer, tag (2), three fields. -/
def lineSize : ℕ := 2 + 4 * d.w

/-- Where the lines start. -/
def lineBase : ℕ := d.M * d.nodeSize

/-- The total number of bits. -/
def total : ℕ := d.lineBase + d.N * d.lineSize

def kind (n : ℕ) : ℕ := fld x (n * d.nodeSize) 3
def left (n : ℕ) : ℕ := fld x (n * d.nodeSize + 3) d.w
def right (n : ℕ) : ℕ := fld x (n * d.nodeSize + 3 + d.w) d.w

def fptr (ℓ : ℕ) : ℕ := fld x (d.lineBase + ℓ * d.lineSize) d.w
def tag (ℓ : ℕ) : ℕ := fld x (d.lineBase + ℓ * d.lineSize + d.w) 2
def fa (ℓ : ℕ) : ℕ := fld x (d.lineBase + ℓ * d.lineSize + d.w + 2) d.w
def fb (ℓ : ℕ) : ℕ := fld x (d.lineBase + ℓ * d.lineSize + 2 * d.w + 2) d.w
def fc (ℓ : ℕ) : ℕ := fld x (d.lineBase + ℓ * d.lineSize + 3 * d.w + 2) d.w

/-! ## Decoding -/

/-- The formula at node `n` (a node whose children are not below it decodes to `A`; the checker
rejects such tables). -/
def form (n : ℕ) : Form :=
  if _h : d.left x n < n ∧ d.right x n < n then
    match d.kind x n with
    | 0 => .var (d.left x n)
    | 1 => .neg (form (d.left x n))
    | 2 => .and (form (d.left x n)) (form (d.right x n))
    | 3 => .or (form (d.left x n)) (form (d.right x n))
    | 4 => .imp (form (d.left x n)) (form (d.right x n))
    | _ => fA
  else if d.kind x n = 0 then .var (d.left x n) else fA
termination_by n
decreasing_by all_goals omega

/-- Node `n` is `l → r`. -/
def isImp (n l r : ℕ) : Bool := d.kind x n == 4 && d.left x n == l && d.right x n == r

/-- Node `n` is `¬ l`. -/
def isNeg (n l : ℕ) : Bool := d.kind x n == 1 && d.left x n == l

/-! ## The checker -/

/-- The table is a DAG: every node's children are below it (a variable's fields are free), and
every kind is valid. -/
def tableOK : Bool :=
  (List.range d.M).all fun n =>
    d.kind x n == 0 || (d.kind x n ≤ 4 && decide (d.left x n < n) && decide (d.right x n < n))

/-- Line `ℓ` is justified. -/
def lineOK (ℓ : ℕ) : Bool :=
  let f := d.fptr x ℓ
  let a := d.fa x ℓ
  let b := d.fb x ℓ
  let c := d.fc x ℓ
  decide (f < d.M) &&
    match d.tag x ℓ with
    | 0 => -- K: a → (b → a)
      d.isImp x f a (d.right x f) && d.isImp x (d.right x f) b a
    | 1 => -- S: (a → (b → c)) → ((a → b) → (a → c))
      let p := d.left x f
      let q := d.right x f
      d.kind x f == 4 &&
        d.isImp x p a (d.right x p) && d.isImp x (d.right x p) b c &&
        d.kind x q == 4 && d.isImp x (d.left x q) a b && d.isImp x (d.right x q) a c
    | 2 => -- CP: (¬b → ¬a) → (a → b)
      let p := d.left x f
      d.kind x f == 4 && d.kind x p == 4 &&
        d.isNeg x (d.left x p) b && d.isNeg x (d.right x p) a &&
        d.isImp x (d.right x f) a b
    | _ => -- modus ponens from lines a (P) and b (P → Q)
      decide (a < ℓ) && decide (b < ℓ) && d.isImp x (d.fptr x b) (d.fptr x a) f

/-- **The encoded derivation checker.** -/
def encCheck : Bool := d.tableOK x && (List.range d.N).all (d.lineOK x)

/-- The decoded derivation. -/
def just (ℓ : ℕ) : Just :=
  match d.tag x ℓ with
  | 0 => .ax 0 (d.form x (d.fa x ℓ)) (d.form x (d.fb x ℓ)) (d.form x (d.fc x ℓ))
  | 1 => .ax 1 (d.form x (d.fa x ℓ)) (d.form x (d.fb x ℓ)) (d.form x (d.fc x ℓ))
  | 2 => .ax 2 (d.form x (d.fa x ℓ)) (d.form x (d.fb x ℓ)) (d.form x (d.fc x ℓ))
  | _ => .mp (d.fa x ℓ) (d.fb x ℓ)

def decode : List (Form × Just) :=
  (List.range d.N).map fun ℓ => (d.form x (d.fptr x ℓ), d.just x ℓ)

/-! ## Soundness -/

theorem form_imp {n : ℕ} (hk : d.kind x n = 4) (hl : d.left x n < n) (hr : d.right x n < n) :
    d.form x n = .imp (d.form x (d.left x n)) (d.form x (d.right x n)) := by
  rw [form]; simp [hl, hr, hk]

theorem form_neg {n : ℕ} (hk : d.kind x n = 1) (hl : d.left x n < n) (hr : d.right x n < n) :
    d.form x n = .neg (d.form x (d.left x n)) := by
  rw [form]; simp [hl, hr, hk]

/-- In a checked table, a node of kind 1 to 4 has its children below it. -/
theorem table_below (ht : d.tableOK x = true) {n : ℕ} (hn : n < d.M) (hk : d.kind x n ≠ 0) :
    d.kind x n ≤ 4 ∧ d.left x n < n ∧ d.right x n < n := by
  simp only [tableOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht n hn with h | ⟨⟨h1, h2⟩, h3⟩
  · exact absurd h hk
  · exact ⟨h1, h2, h3⟩

/-- An `isImp` node in a checked table decodes to an implication. -/
theorem form_of_isImp (ht : d.tableOK x = true) {n l r : ℕ} (hn : n < d.M)
    (h : d.isImp x n l r = true) : d.form x n = .imp (d.form x l) (d.form x r) ∧ l < n ∧ r < n := by
  simp only [isImp, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hk, hl⟩, hr⟩ := h
  obtain ⟨-, h1, h2⟩ := d.table_below x ht hn (by omega)
  subst hl hr
  exact ⟨d.form_imp x hk h1 h2, h1, h2⟩

theorem form_of_isNeg (ht : d.tableOK x = true) {n l : ℕ} (hn : n < d.M)
    (h : d.isNeg x n l = true) : d.form x n = .neg (d.form x l) ∧ l < n := by
  simp only [isNeg, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hk, hl⟩ := h
  obtain ⟨-, h1, h2⟩ := d.table_below x ht hn (by omega)
  subst hl
  exact ⟨d.form_neg x hk h1 h2, h1⟩

/-- **A justified line's formula is what `checkDeriv`'s line check asks for.** -/
theorem lineOK_lineOK (ht : d.tableOK x = true) (ℓ : ℕ) (h : d.lineOK x ℓ = true)
    (prev : List Form)
    (hget : ∀ i < ℓ, prev[i]? = some (d.form x (d.fptr x i)))
    (hlow : ∀ i < ℓ, d.fptr x i < d.M) :
    Ant.lineOK prev (d.form x (d.fptr x ℓ)) (d.just x ℓ) = true := by
  simp only [Dims.lineOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hf, h⟩ := h
  set f := d.fptr x ℓ
  unfold just
  split at h
  · -- K
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, -, hx⟩ := d.form_of_isImp x ht hf h1
    obtain ⟨e2, -, -⟩ := d.form_of_isImp x ht (by omega) h2
    simp only [Ant.lineOK, decide_eq_true_eq, schema, axK, Form.subst, sub3, fA, fB]
    rw [e1, e2]; simp
  · -- S
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hk, h1⟩, h2⟩, hkq⟩, h3⟩, h4⟩ := h
    obtain ⟨-, hpl, hql⟩ := d.table_below x ht hf (by omega)
    have ef := d.form_imp x hk hpl hql
    obtain ⟨ep, -, hr⟩ := d.form_of_isImp x ht (by omega) h1
    obtain ⟨er, -, -⟩ := d.form_of_isImp x ht (by omega) h2
    obtain ⟨-, hs, ht'⟩ := d.table_below x ht (n := d.right x f) (by omega) (by omega)
    have eq := d.form_imp x hkq hs ht'
    obtain ⟨es, -, -⟩ := d.form_of_isImp x ht (by omega) h3
    obtain ⟨et, -, -⟩ := d.form_of_isImp x ht (by omega) h4
    simp only [Ant.lineOK, decide_eq_true_eq, schema, axS, Form.subst, sub3, fA, fB, fC]
    rw [ef, ep, er, eq, es, et]; simp
  · -- CP
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hk, hkp⟩, h1⟩, h2⟩, h3⟩ := h
    obtain ⟨-, hpl, hql⟩ := d.table_below x ht hf (by omega)
    have ef := d.form_imp x hk hpl hql
    obtain ⟨-, hnb, hna⟩ := d.table_below x ht (n := d.left x f) (by omega) (by omega)
    have ep := d.form_imp x hkp hnb hna
    obtain ⟨enb, -⟩ := d.form_of_isNeg x ht (by omega) h1
    obtain ⟨ena, -⟩ := d.form_of_isNeg x ht (by omega) h2
    obtain ⟨eq, -, -⟩ := d.form_of_isImp x ht (by omega) h3
    simp only [Ant.lineOK, decide_eq_true_eq, schema, axCP, Form.subst, sub3, fA, fB]
    rw [ef, ep, enb, ena, eq]; simp
  · -- modus ponens
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, hi⟩ := h
    have hgf : d.fptr x (d.fb x ℓ) < d.M := hlow _ hb
    obtain ⟨e, -, -⟩ := d.form_of_isImp x ht hgf hi
    simp only [Ant.lineOK, hget _ ha, hget _ hb, decide_eq_true_eq]
    exact e

/-! ## Encoding -/

/-- A number as `k` bits, least significant first. -/
def bitsOf (n : ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => (n % 2 == 1) :: bitsOf (n / 2) k

/-- The bits of a node table (kind, left, right) and lines (pointer, tag, three fields). -/
def encode (nodes : List (ℕ × ℕ × ℕ)) (lines : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : List Bool :=
  nodes.flatMap (fun n => bitsOf n.1 3 ++ bitsOf n.2.1 d.w ++ bitsOf n.2.2 d.w) ++
    lines.flatMap fun l =>
      bitsOf l.1 d.w ++ bitsOf l.2.1 2 ++ bitsOf l.2.2.1 d.w ++ bitsOf l.2.2.2.1 d.w ++
        bitsOf l.2.2.2.2 d.w

/-- The lines from `ℓ` on, `k` of them. -/
def decodeFrom (ℓ k : ℕ) : List (Form × Just) :=
  (List.range' ℓ k).map fun i => (d.form x (d.fptr x i), d.just x i)

theorem checkDeriv_from (ht : d.tableOK x = true) :
    ∀ (k ℓ : ℕ), (∀ i < ℓ + k, d.lineOK x i = true) →
      checkDeriv ((List.range ℓ).map fun i => d.form x (d.fptr x i)) (d.decodeFrom x ℓ k) = true
  | 0, ℓ, _ => by simp [decodeFrom, checkDeriv]
  | k + 1, ℓ, hl => by
    have hlow : ∀ i < ℓ, d.fptr x i < d.M := fun i hi => by
      have := hl i (by omega)
      simp only [Dims.lineOK, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    simp only [decodeFrom, List.range'_succ, List.map_cons, checkDeriv, Bool.and_eq_true]
    refine ⟨d.lineOK_lineOK x ht ℓ (hl ℓ (by omega)) _ (fun i hi => ?_) hlow, ?_⟩
    · simp [List.getElem?_range hi]
    · have := checkDeriv_from ht k (ℓ + 1) (fun i hi => hl i (by omega))
      simpa [decodeFrom, List.range_succ] using this

/-- **The decoded derivation passes `checkDeriv`.** -/
theorem encCheck_checkDeriv (h : d.encCheck x = true) : checkDeriv [] (d.decode x) = true := by
  simp only [encCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := d.checkDeriv_from x h.1 d.N 0 (fun i hi => h.2 i (by omega))
  simpa [decodeFrom, decode, List.range_eq_range'] using this

/-- **Every line's formula is provable.** -/
theorem encCheck_provable (h : d.encCheck x = true) {ℓ : ℕ} (hℓ : ℓ < d.N) :
    Provable (d.form x (d.fptr x ℓ)) := by
  refine checkDeriv_sound [] (d.decode x) (by simp) (d.encCheck_checkDeriv x h) _ ?_
  simp only [decode, List.map_map, List.mem_map, List.mem_range, Function.comp]
  exact ⟨ℓ, hℓ, rfl⟩

/-! ## A derivation of a given formula -/

/-- Node `n` holds the formula `φ`: a fixed chain of lookups along `φ`. -/
def isForm : Form → ℕ → Bool
  | .var k, n => d.kind x n == 0 && d.left x n == k
  | .neg f, n => d.kind x n == 1 && isForm f (d.left x n)
  | .and f g, n => d.kind x n == 2 && isForm f (d.left x n) && isForm g (d.right x n)
  | .or f g, n => d.kind x n == 3 && isForm f (d.left x n) && isForm g (d.right x n)
  | .imp f g, n => d.kind x n == 4 && isForm f (d.left x n) && isForm g (d.right x n)

/-- **A derivation of `φ`**: checked, at least one line, and the last line holds `φ`. -/
def encCheckFor (φ : Form) : Bool :=
  d.encCheck x && decide (0 < d.N) && d.isForm x φ (d.fptr x (d.N - 1))

theorem form_two {n : ℕ} (hk : d.kind x n = 2) (hl : d.left x n < n) (hr : d.right x n < n) :
    d.form x n = .and (d.form x (d.left x n)) (d.form x (d.right x n)) := by
  rw [form]; simp [hl, hr, hk]

theorem form_three {n : ℕ} (hk : d.kind x n = 3) (hl : d.left x n < n) (hr : d.right x n < n) :
    d.form x n = .or (d.form x (d.left x n)) (d.form x (d.right x n)) := by
  rw [form]; simp [hl, hr, hk]

/-- In a checked table, a node that holds `φ` decodes to `φ`. -/
theorem form_of_isForm (ht : d.tableOK x = true) :
    ∀ (φ : Form) (n : ℕ), n < d.M → d.isForm x φ n = true → d.form x n = φ := by
  intro φ
  induction φ with
  | var k =>
    intro n _ h
    simp only [isForm, Bool.and_eq_true, beq_iff_eq] at h
    rw [form]; split_ifs <;> simp_all
  | neg f ih =>
    intro n hn h
    simp only [isForm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, hl, hr⟩ := d.table_below x ht hn (by omega)
    rw [d.form_neg x h.1 hl hr, ih _ (by omega) h.2]
  | and f g ihf ihg =>
    intro n hn h
    simp only [isForm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, hl, hr⟩ := d.table_below x ht hn (by omega)
    rw [d.form_two x h.1.1 hl hr, ihf _ (by omega) h.1.2, ihg _ (by omega) h.2]
  | or f g ihf ihg =>
    intro n hn h
    simp only [isForm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, hl, hr⟩ := d.table_below x ht hn (by omega)
    rw [d.form_three x h.1.1 hl hr, ihf _ (by omega) h.1.2, ihg _ (by omega) h.2]
  | imp f g ihf ihg =>
    intro n hn h
    simp only [isForm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, hl, hr⟩ := d.table_below x ht hn (by omega)
    rw [d.form_imp x h.1.1 hl hr, ihf _ (by omega) h.1.2, ihg _ (by omega) h.2]

/-- **What the check for `φ` accepts proves `φ`.** -/
theorem encCheckFor_provable {φ : Form} (h : d.encCheckFor x φ = true) : Provable φ := by
  simp only [encCheckFor, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hN⟩, hφ⟩ := h
  have hc' := hc
  simp only [encCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc'
  have hl := hc'.2 (d.N - 1) (by omega)
  simp only [Dims.lineOK, Bool.and_eq_true, decide_eq_true_eq] at hl
  have := d.encCheck_provable x hc (ℓ := d.N - 1) (by omega)
  rwa [d.form_of_isForm x hc'.1 φ _ hl.1 hφ] at this

end Dims

/-! ## Example: the classic derivation of `A → A` -/

/-- Seven nodes, five lines, 3-bit fields. -/
def idDims : Dims := ⟨3, 7, 5⟩

/-- `A`, `A → A`, `(A → A) → A`, `A → ((A → A) → A)`, `A → (A → A)`,
`(A → (A → A)) → (A → A)`, and line 2's S instance. -/
def idNodes : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (4, 0, 0), (4, 1, 0), (4, 0, 2), (4, 0, 1), (4, 4, 1), (4, 3, 5)]

/-- K, S, modus ponens from lines 0 and 1, K, modus ponens from lines 3 and 2. -/
def idLines : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(3, 0, 0, 1, 0), (6, 1, 0, 1, 0), (5, 3, 0, 1, 0), (4, 0, 0, 0, 0), (1, 3, 3, 2, 0)]

def idBits (n : ℕ) : Bool := (idDims.encode idNodes idLines).getD n false

theorem idBits_check : idDims.encCheck idBits = true := by decide

/-- It is a derivation of `A → A`. -/
theorem idBits_checkFor : idDims.encCheckFor idBits (.imp fA fA) = true := by decide

theorem provable_id_enc : Provable (.imp fA fA) :=
  idDims.encCheckFor_provable idBits idBits_checkFor

end Ant
