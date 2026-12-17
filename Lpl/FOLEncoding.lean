import Lpl.FOL
import Lpl.DerivEncoding

/-!
# First-order derivations as bits

As for propositional derivations (`Lpl/DerivEncoding.lean`), a first-order derivation is encoded
in fixed-width fields, so that its checker is a fixed sequence of pointer lookups and comparisons
of fields:

* a **node table** of `M` nodes: node `n` has a kind (3 bits) and two `w`-bit fields:
  0 atom (relation symbol, pointer to its argument list), 1 `¬` (child, unused),
  2 `→` (children), 3 `∀` (child, unused), 4 an argument list cell (variable, pointer to the rest
  of the list), 5 the empty argument list. Pointers point below their node.
* a **claim table** of `C` claims. Claim `c` says: *node `b` is node `a` with its variables renamed
  by `upk k ρ`*, the renaming `ρ` moved under `k` binders, where `ρ` is "shift up" (mode 0, for
  `φ↑`) or "instantiate with `y`" (mode 1, for `φ[y]`). It holds fields `a, b, k`, the mode (1 bit),
  `y`, and two earlier claims `c₁, c₂` for the children. Its check is local: `a` and `b` have the
  same kind, the claims for the children are earlier and about the children (at depth `k + 1`
  under `∀`), and an argument list cell's variable is renamed: `x ↦ x` below `k`, otherwise
  `ρ (x - k) + k`.
* `N` **lines**: a pointer to the formula's node, a tag (3 bits: K, S, CP, `∀`-elimination,
  `∀` over `→`, modus ponens, generalization) and three `w`-bit fields: the substituted nodes of
  K, S, CP; the claim of a `∀` axiom; the earlier lines of modus ponens and generalization.

**`encCheck`**: the table and the claims are well formed and every line is justified.
**`claim_sound`**: a checked claim is true of the decoded formulas (`rename`) and argument lists.
**`encCheck_checkDeriv`**: the decoded derivation passes the first-order `checkDeriv`;
**`encCheckFor_provable`**: if moreover the last line holds `φ`, then `φ` is provable.
-/

namespace Ant
namespace FOL

/-! ## Renamings under binders -/

/-- The renaming `ρ` moved under `k` binders. -/
def upk : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, ρ => ρ
  | k + 1, ρ => up (upk k ρ)

/-- **A renaming under `k` binders**: the bound variables stay, the others are renamed and shifted
back. -/
theorem upk_eq (ρ : ℕ → ℕ) : ∀ (k x : ℕ), upk k ρ x = if x < k then x else ρ (x - k) + k
  | 0, x => by simp [upk]
  | k + 1, 0 => by simp [upk, up]
  | k + 1, x + 1 => by
    simp only [upk, up, upk_eq ρ k x]
    by_cases h : x < k
    · simp [h]
    · simp only [h, ↓reduceIte, show ¬ x + 1 < k + 1 by omega,
        show x + 1 - (k + 1) = x - k by omega]
      omega

/-- The renaming of mode `m`: 1 instantiates with `y`, anything else shifts up. -/
def rho (m y : ℕ) : ℕ → ℕ := if m = 1 then inst y else Nat.succ

/-- A variable, renamed by mode `m` under `k` binders. -/
def renVar (m y k v : ℕ) : ℕ := if v < k then v else rho m y (v - k) + k

theorem upk_rho (m y k v : ℕ) : upk k (rho m y) v = renVar m y k v := by
  rw [upk_eq, renVar]

/-! ## Fields -/

/-- The sizes: `w`-bit fields, `M` nodes, `C` claims, `N` lines. -/
structure FDims where
  w : ℕ
  M : ℕ
  C : ℕ
  N : ℕ

namespace FDims

variable (d : FDims) (x : ℕ → Bool)

/-- Bits per node: kind (3) and two fields. -/
def nodeSize : ℕ := 3 + 2 * d.w
/-- Bits per claim: `a, b, k`, mode (1), `y`, `c₁, c₂`. -/
def claimSize : ℕ := 1 + 6 * d.w
/-- Bits per line: pointer, tag (3), three fields. -/
def lineSize : ℕ := 3 + 4 * d.w

def claimBase : ℕ := d.M * d.nodeSize
def lineBase : ℕ := d.claimBase + d.C * d.claimSize
def total : ℕ := d.lineBase + d.N * d.lineSize

def kind (n : ℕ) : ℕ := fld x (n * d.nodeSize) 3
def left (n : ℕ) : ℕ := fld x (n * d.nodeSize + 3) d.w
def right (n : ℕ) : ℕ := fld x (n * d.nodeSize + 3 + d.w) d.w

def cA (c : ℕ) : ℕ := fld x (d.claimBase + c * d.claimSize) d.w
def cB (c : ℕ) : ℕ := fld x (d.claimBase + c * d.claimSize + d.w) d.w
def cK (c : ℕ) : ℕ := fld x (d.claimBase + c * d.claimSize + 2 * d.w) d.w
def cM (c : ℕ) : ℕ := fld x (d.claimBase + c * d.claimSize + 3 * d.w) 1
def cY (c : ℕ) : ℕ := fld x (d.claimBase + c * d.claimSize + 3 * d.w + 1) d.w
def c1 (c : ℕ) : ℕ := fld x (d.claimBase + c * d.claimSize + 4 * d.w + 1) d.w
def c2 (c : ℕ) : ℕ := fld x (d.claimBase + c * d.claimSize + 5 * d.w + 1) d.w

def fptr (ℓ : ℕ) : ℕ := fld x (d.lineBase + ℓ * d.lineSize) d.w
def tag (ℓ : ℕ) : ℕ := fld x (d.lineBase + ℓ * d.lineSize + d.w) 3
def fa (ℓ : ℕ) : ℕ := fld x (d.lineBase + ℓ * d.lineSize + d.w + 3) d.w
def fb (ℓ : ℕ) : ℕ := fld x (d.lineBase + ℓ * d.lineSize + 2 * d.w + 3) d.w
def fc (ℓ : ℕ) : ℕ := fld x (d.lineBase + ℓ * d.lineSize + 3 * d.w + 3) d.w

/-! ## Decoding -/

/-- The argument list at node `n`. -/
def args (n : ℕ) : List ℕ :=
  if _h : d.right x n < n then
    if d.kind x n = 4 then d.left x n :: args (d.right x n) else []
  else []
termination_by n
decreasing_by omega

/-- What a node that is not a formula decodes to. -/
def junk : Formula := .atom 0 []

/-- The formula at node `n`. -/
def form (n : ℕ) : Formula :=
  if _h : d.left x n < n ∧ d.right x n < n then
    match d.kind x n with
    | 0 => .atom (d.left x n) (d.args x (d.right x n))
    | 1 => .neg (form (d.left x n))
    | 2 => .imp (form (d.left x n)) (form (d.right x n))
    | 3 => .all (form (d.left x n))
    | _ => junk
  else if d.kind x n = 0 then .atom (d.left x n) (d.args x (d.right x n)) else junk
termination_by n
decreasing_by all_goals omega

/-- The renaming claim `c` is about. -/
def ren (c : ℕ) : ℕ → ℕ := upk (d.cK x c) (rho (d.cM x c) (d.cY x c))

/-! ## The checker -/

/-- One node is well formed: a valid kind, the pointers below it. -/
def nodeOK (n : ℕ) : Bool :=
  decide (d.kind x n ≤ 5) && (d.kind x n == 5 || decide (d.right x n < n)) &&
    (d.kind x n == 0 || d.kind x n == 4 || d.kind x n == 5 || decide (d.left x n < n))

/-- The table is well formed. -/
def tableOK : Bool := (List.range d.M).all (d.nodeOK x)

/-- Claim `e` is earlier than `c`, about nodes `p` and `q`, at depth `k`, with `c`'s renaming. -/
def sub (c e p q k : ℕ) : Bool :=
  decide (e < c) && d.cA x e == p && d.cB x e == q && d.cK x e == k &&
    d.cM x e == d.cM x c && d.cY x e == d.cY x c

/-- **Claim `c` is checked**: its nodes are in the table, of the same kind, and its children's
claims are earlier claims. -/
def claimOK (c : ℕ) : Bool :=
  let a := d.cA x c
  let b := d.cB x c
  let k := d.cK x c
  decide (a < d.M) && decide (b < d.M) && d.kind x a == d.kind x b &&
    match d.kind x a with
    | 0 => d.left x a == d.left x b && d.sub x c (d.c1 x c) (d.right x a) (d.right x b) k
    | 1 => d.sub x c (d.c1 x c) (d.left x a) (d.left x b) k
    | 2 => d.sub x c (d.c1 x c) (d.left x a) (d.left x b) k &&
        d.sub x c (d.c2 x c) (d.right x a) (d.right x b) k
    | 3 => d.sub x c (d.c1 x c) (d.left x a) (d.left x b) (k + 1)
    | 4 => d.left x b == renVar (d.cM x c) (d.cY x c) k (d.left x a) &&
        d.sub x c (d.c1 x c) (d.right x a) (d.right x b) k
    | _ => true

def claimsOK : Bool := (List.range d.C).all (d.claimOK x)

/-- Node `n` is `l → r`. -/
def isImp (n l r : ℕ) : Bool := d.kind x n == 2 && d.left x n == l && d.right x n == r

/-- Node `n` is `¬ l`. -/
def isNeg (n l : ℕ) : Bool := d.kind x n == 1 && d.left x n == l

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
      d.kind x f == 2 &&
        d.isImp x p a (d.right x p) && d.isImp x (d.right x p) b c &&
        d.kind x q == 2 && d.isImp x (d.left x q) a b && d.isImp x (d.right x q) a c
    | 2 => -- CP: (¬b → ¬a) → (a → b)
      let p := d.left x f
      d.kind x f == 2 && d.kind x p == 2 &&
        d.isNeg x (d.left x p) b && d.isNeg x (d.right x p) a &&
        d.isImp x (d.right x f) a b
    | 3 => -- ∀-elimination: ∀ φ → φ[y], with claim a: φ renamed by `inst y` is the right side
      decide (a < d.C) && d.kind x f == 2 && d.kind x (d.left x f) == 3 &&
        d.cA x a == d.left x (d.left x f) && d.cB x a == d.right x f &&
        d.cK x a == 0 && d.cM x a == 1
    | 4 => -- ∀ over →: ∀ (φ↑ → ψ) → (φ → ∀ ψ), with claim a: φ shifted up is φ↑
      let p := d.left x f
      let q := d.left x p
      let r := d.right x f
      let s := d.right x r
      decide (a < d.C) && d.kind x f == 2 && d.kind x p == 3 && d.kind x q == 2 &&
        d.kind x r == 2 && d.kind x s == 3 && d.left x s == d.right x q &&
        d.cA x a == d.left x r && d.cB x a == d.left x q && d.cK x a == 0 && d.cM x a == 0
    | 5 => -- modus ponens from lines a (P) and b (P → Q)
      decide (a < ℓ) && decide (b < ℓ) && d.isImp x (d.fptr x b) (d.fptr x a) f
    | 6 => -- generalization of line a
      decide (a < ℓ) && d.kind x f == 3 && d.left x f == d.fptr x a
    | _ => false

/-- **The encoded first-order derivation checker.** -/
def encCheck : Bool :=
  d.tableOK x && d.claimsOK x && (List.range d.N).all (d.lineOK x)

/-- The decoded justification of line `ℓ`. -/
def just (ℓ : ℕ) : Just :=
  let f := d.fptr x ℓ
  match d.tag x ℓ with
  | 0 => .prop 0 (d.form x (d.fa x ℓ)) (d.form x (d.fb x ℓ)) (d.form x (d.fc x ℓ))
  | 1 => .prop 1 (d.form x (d.fa x ℓ)) (d.form x (d.fb x ℓ)) (d.form x (d.fc x ℓ))
  | 2 => .prop 2 (d.form x (d.fa x ℓ)) (d.form x (d.fb x ℓ)) (d.form x (d.fc x ℓ))
  | 3 => .allE (d.form x (d.left x (d.left x f))) (d.cY x (d.fa x ℓ))
  | 4 => .allD (d.form x (d.left x (d.right x f))) (d.form x (d.right x (d.left x (d.left x f))))
  | 5 => .mp (d.fa x ℓ) (d.fb x ℓ)
  | _ => .gen (d.fa x ℓ)

/-- The decoded derivation. -/
def decode : List (Formula × Just) :=
  (List.range d.N).map fun ℓ => (d.form x (d.fptr x ℓ), d.just x ℓ)

/-! ## Decoding lemmas -/

theorem args_cons {n : ℕ} (hk : d.kind x n = 4) (hr : d.right x n < n) :
    d.args x n = d.left x n :: d.args x (d.right x n) := by
  rw [args]; simp [hr, hk]

theorem args_of_ne {n : ℕ} (hk : d.kind x n ≠ 4) : d.args x n = [] := by
  rw [args]; split_ifs <;> simp_all

theorem form_atom {n : ℕ} (hk : d.kind x n = 0) :
    d.form x n = .atom (d.left x n) (d.args x (d.right x n)) := by
  rw [form]; split_ifs <;> simp_all

theorem form_neg {n : ℕ} (hk : d.kind x n = 1) (hl : d.left x n < n) (hr : d.right x n < n) :
    d.form x n = .neg (d.form x (d.left x n)) := by
  rw [form]; simp [hl, hr, hk]

theorem form_imp {n : ℕ} (hk : d.kind x n = 2) (hl : d.left x n < n) (hr : d.right x n < n) :
    d.form x n = .imp (d.form x (d.left x n)) (d.form x (d.right x n)) := by
  rw [form]; simp [hl, hr, hk]

theorem form_all {n : ℕ} (hk : d.kind x n = 3) (hl : d.left x n < n) (hr : d.right x n < n) :
    d.form x n = .all (d.form x (d.left x n)) := by
  rw [form]; simp [hl, hr, hk]

theorem form_junk {n : ℕ} (hk : 4 ≤ d.kind x n) : d.form x n = junk := by
  rw [form]
  split_ifs with h
  · split <;> first | rfl | omega
  · omega
  · rfl

/-- A well-formed node: its kind, and its pointers below it. -/
theorem nodeOK_spec {n : ℕ} (h : d.nodeOK x n = true) :
    d.kind x n ≤ 5 ∧ (d.kind x n ≠ 5 → d.right x n < n) ∧
      (d.kind x n = 1 ∨ d.kind x n = 2 ∨ d.kind x n = 3 → d.left x n < n) := by
  simp only [nodeOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun h5 => h2.resolve_left h5, fun h123 => ?_⟩
  rcases h3 with ((h | h) | h) | h <;> omega

theorem table_node (ht : d.tableOK x = true) {n : ℕ} (hn : n < d.M) : d.nodeOK x n = true := by
  simp only [tableOK, List.all_eq_true, List.mem_range] at ht
  exact ht n hn

/-- In a checked table, a node of kind 1 to 3 has both children below it. -/
theorem table_below (ht : d.tableOK x = true) {n : ℕ} (hn : n < d.M)
    (hk : d.kind x n = 1 ∨ d.kind x n = 2 ∨ d.kind x n = 3) :
    d.left x n < n ∧ d.right x n < n := by
  obtain ⟨-, h2, h3⟩ := d.nodeOK_spec x (d.table_node x ht hn)
  exact ⟨h3 hk, h2 (by omega)⟩

/-! ## Claims are true -/

theorem rename_junk (ρ : ℕ → ℕ) : junk.rename ρ = junk := rfl

/-- The facts of a checked `sub`. -/
theorem sub_spec {c e p q k : ℕ} (h : d.sub x c e p q k = true) :
    e < c ∧ d.cA x e = p ∧ d.cB x e = q ∧ d.ren x e = upk k (rho (d.cM x c) (d.cY x c)) := by
  simp only [sub, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, by rw [ren, h4, h5, h6]⟩

/-- **A checked claim is true**: node `b`'s argument list and formula are node `a`'s, renamed. -/
theorem claim_sound (ht : d.tableOK x = true) (hc : d.claimsOK x = true) :
    ∀ c, c < d.C →
      (d.args x (d.cA x c)).map (d.ren x c) = d.args x (d.cB x c) ∧
        (d.form x (d.cA x c)).rename (d.ren x c) = d.form x (d.cB x c) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro hcC
  have h := hc
  simp only [claimsOK, List.all_eq_true, List.mem_range] at h
  have h := h c hcC
  simp only [claimOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hk⟩, h⟩ := h
  set a := d.cA x c
  set b := d.cB x c
  have hren : d.ren x c = upk (d.cK x c) (rho (d.cM x c) (d.cY x c)) := rfl
  -- the claims of the children
  have child : ∀ {e p q : ℕ}, d.sub x c e p q (d.cK x c) = true →
      (d.args x p).map (d.ren x c) = d.args x q ∧ (d.form x p).rename (d.ren x c) = d.form x q :=
    fun {e p q} hs => by
      obtain ⟨he, hp, hq, hr⟩ := d.sub_spec x hs
      have := ih e he (by omega)
      rw [hp, hq, hr, ← hren] at this
      exact this
  obtain ⟨hk5, -, -⟩ := d.nodeOK_spec x (d.table_node x ht ha)
  have hcases : d.kind x a = 0 ∨ d.kind x a = 1 ∨ d.kind x a = 2 ∨ d.kind x a = 3 ∨
      d.kind x a = 4 ∨ d.kind x a = 5 := by omega
  rcases hcases with hk0 | hk1 | hk2 | hk3 | hk4 | hk5
  · -- atom
    simp only [hk0] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hl, hs⟩ := h
    obtain ⟨-, hf⟩ := child hs
    obtain ⟨-, hr1, -⟩ := d.nodeOK_spec x (d.table_node x ht ha)
    refine ⟨by rw [d.args_of_ne x (by omega), d.args_of_ne x (by omega)]; rfl, ?_⟩
    rw [d.form_atom x hk0, d.form_atom x (by omega), Formula.rename, hl]
    obtain ⟨hl', -⟩ := child hs
    rw [hl']
  · -- ¬
    simp only [hk1] at h
    obtain ⟨-, hf⟩ := child h
    obtain ⟨hla, hra⟩ := d.table_below x ht ha (Or.inl hk1)
    obtain ⟨hlb, hrb⟩ := d.table_below x ht hb (Or.inl (by omega))
    refine ⟨by rw [d.args_of_ne x (by omega), d.args_of_ne x (by omega)]; rfl, ?_⟩
    rw [d.form_neg x hk1 hla hra, d.form_neg x (by omega) hlb hrb, Formula.rename, hf]
  · -- →
    simp only [hk2] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, hf1⟩ := child h.1
    obtain ⟨-, hf2⟩ := child h.2
    obtain ⟨hla, hra⟩ := d.table_below x ht ha (Or.inr (Or.inl hk2))
    obtain ⟨hlb, hrb⟩ := d.table_below x ht hb (Or.inr (Or.inl (by omega)))
    refine ⟨by rw [d.args_of_ne x (by omega), d.args_of_ne x (by omega)]; rfl, ?_⟩
    rw [d.form_imp x hk2 hla hra, d.form_imp x (by omega) hlb hrb, Formula.rename, hf1, hf2]
  · -- ∀
    simp only [hk3] at h
    obtain ⟨he, hp, hq, hr⟩ := d.sub_spec x h
    have := (ih _ he (by omega)).2
    rw [hp, hq, hr] at this
    obtain ⟨hla, hra⟩ := d.table_below x ht ha (Or.inr (Or.inr hk3))
    obtain ⟨hlb, hrb⟩ := d.table_below x ht hb (Or.inr (Or.inr (by omega)))
    refine ⟨by rw [d.args_of_ne x (by omega), d.args_of_ne x (by omega)]; rfl, ?_⟩
    rw [d.form_all x hk3 hla hra, d.form_all x (by omega) hlb hrb, Formula.rename, hren]
    exact congrArg Formula.all this
  · -- an argument list cell
    simp only [hk4] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hv, hs⟩ := h
    obtain ⟨hl, -⟩ := child hs
    obtain ⟨-, hra, -⟩ := d.nodeOK_spec x (d.table_node x ht ha)
    obtain ⟨-, hrb, -⟩ := d.nodeOK_spec x (d.table_node x ht hb)
    refine ⟨?_, by rw [d.form_junk x (by omega), d.form_junk x (by omega)]; rfl⟩
    rw [d.args_cons x hk4 (hra (by omega)), d.args_cons x (by omega) (hrb (by omega)),
      List.map_cons, hl, hv, hren, upk_rho]
  · -- the empty list
    refine ⟨by rw [d.args_of_ne x (by omega), d.args_of_ne x (by omega)]; rfl, ?_⟩
    rw [d.form_junk x (by omega), d.form_junk x (by omega)]
    rfl

/-! ## Lines are justified -/

/-- An `isImp` node in a checked table decodes to an implication. -/
theorem form_of_isImp (ht : d.tableOK x = true) {n l r : ℕ} (hn : n < d.M)
    (h : d.isImp x n l r = true) : d.form x n = .imp (d.form x l) (d.form x r) ∧ l < n ∧ r < n := by
  simp only [isImp, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hk, hl⟩, hr⟩ := h
  obtain ⟨h1, h2⟩ := d.table_below x ht hn (Or.inr (Or.inl hk))
  subst hl hr
  exact ⟨d.form_imp x hk h1 h2, h1, h2⟩

theorem form_of_isNeg (ht : d.tableOK x = true) {n l : ℕ} (hn : n < d.M)
    (h : d.isNeg x n l = true) : d.form x n = .neg (d.form x l) ∧ l < n := by
  simp only [isNeg, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hk, hl⟩ := h
  obtain ⟨h1, h2⟩ := d.table_below x ht hn (Or.inl hk)
  subst hl
  exact ⟨d.form_neg x hk h1 h2, h1⟩

theorem form_of_two (ht : d.tableOK x = true) {n : ℕ} (hn : n < d.M) (hk : d.kind x n = 2) :
    d.form x n = .imp (d.form x (d.left x n)) (d.form x (d.right x n)) ∧
      d.left x n < n ∧ d.right x n < n := by
  obtain ⟨h1, h2⟩ := d.table_below x ht hn (Or.inr (Or.inl hk))
  exact ⟨d.form_imp x hk h1 h2, h1, h2⟩

theorem form_of_three (ht : d.tableOK x = true) {n : ℕ} (hn : n < d.M) (hk : d.kind x n = 3) :
    d.form x n = .all (d.form x (d.left x n)) ∧ d.left x n < n := by
  obtain ⟨h1, h2⟩ := d.table_below x ht hn (Or.inr (Or.inr hk))
  exact ⟨d.form_all x hk h1 h2, h1⟩

/-- A claim checked at depth 0 in mode `m` renames by `rho m y`. -/
theorem claim_root (ht : d.tableOK x = true) (hc : d.claimsOK x = true) {c : ℕ} (hcC : c < d.C)
    (hk : d.cK x c = 0) :
    (d.form x (d.cA x c)).rename (rho (d.cM x c) (d.cY x c)) = d.form x (d.cB x c) := by
  have := (d.claim_sound x ht hc c hcC).2
  rwa [ren, hk, upk] at this

/-- **A justified line's formula is what the first-order `lineOK` asks for.** -/
theorem lineOK_lineOK (ht : d.tableOK x = true) (hc : d.claimsOK x = true) (ℓ : ℕ)
    (h : d.lineOK x ℓ = true) (prev : List Formula)
    (hget : ∀ i < ℓ, prev[i]? = some (d.form x (d.fptr x i)))
    (hlow : ∀ i < ℓ, d.fptr x i < d.M) :
    FOL.lineOK prev (d.form x (d.fptr x ℓ)) (d.just x ℓ) = true := by
  simp only [FDims.lineOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hf, h⟩ := h
  set f := d.fptr x ℓ
  split at h
  next htag =>
    -- K
    have hj : d.just x ℓ = .prop 0 (d.form x (d.fa x ℓ)) (d.form x (d.fb x ℓ))
        (d.form x (d.fc x ℓ)) := by simp only [just, htag]
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, -, hx⟩ := d.form_of_isImp x ht hf h1
    obtain ⟨e2, -, -⟩ := d.form_of_isImp x ht (by omega) h2
    rw [hj]
    simp only [FOL.lineOK, decide_eq_true_eq, propAx, schema, axK, ofForm, sub3, fA, fB]
    rw [e1, e2]; simp
  next htag =>
    -- S
    have hj : d.just x ℓ = .prop 1 (d.form x (d.fa x ℓ)) (d.form x (d.fb x ℓ))
        (d.form x (d.fc x ℓ)) := by simp only [just, htag]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hk, h1⟩, h2⟩, hkq⟩, h3⟩, h4⟩ := h
    obtain ⟨ef, hpl, hql⟩ := d.form_of_two x ht hf hk
    obtain ⟨ep, -, hr⟩ := d.form_of_isImp x ht (by omega) h1
    obtain ⟨er, -, -⟩ := d.form_of_isImp x ht (by omega) h2
    obtain ⟨eq, hs, ht'⟩ := d.form_of_two x ht (by omega) hkq
    obtain ⟨es, -, -⟩ := d.form_of_isImp x ht (by omega) h3
    obtain ⟨et, -, -⟩ := d.form_of_isImp x ht (by omega) h4
    rw [hj]
    simp only [FOL.lineOK, decide_eq_true_eq, propAx, schema, axS, ofForm, sub3, fA, fB, fC]
    rw [ef, ep, er, eq, es, et]; simp
  next htag =>
    -- CP
    have hj : d.just x ℓ = .prop 2 (d.form x (d.fa x ℓ)) (d.form x (d.fb x ℓ))
        (d.form x (d.fc x ℓ)) := by simp only [just, htag]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hk, hkp⟩, h1⟩, h2⟩, h3⟩ := h
    obtain ⟨ef, hpl, hql⟩ := d.form_of_two x ht hf hk
    obtain ⟨ep, hnb, hna⟩ := d.form_of_two x ht (by omega) hkp
    obtain ⟨enb, -⟩ := d.form_of_isNeg x ht (by omega) h1
    obtain ⟨ena, -⟩ := d.form_of_isNeg x ht (by omega) h2
    obtain ⟨eq, -, -⟩ := d.form_of_isImp x ht (by omega) h3
    rw [hj]
    simp only [FOL.lineOK, decide_eq_true_eq, propAx, schema, axCP, ofForm, sub3, fA, fB]
    rw [ef, ep, enb, ena, eq]; simp
  next htag =>
    -- ∀-elimination
    have hj : d.just x ℓ = .allE (d.form x (d.left x (d.left x f))) (d.cY x (d.fa x ℓ)) := by
      simp only [just, htag, f]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hac, hk⟩, hkl⟩, hA⟩, hB⟩, hK⟩, hM⟩ := h
    obtain ⟨ef, hl, -⟩ := d.form_of_two x ht hf hk
    obtain ⟨el, -⟩ := d.form_of_three x ht (by omega) hkl
    have hcl := d.claim_root x ht hc hac hK
    rw [hA, hB, hM] at hcl
    rw [hj]
    simp only [FOL.lineOK, allEAx]
    rw [ef, el, ← hcl]
    simp [rho]
  next htag =>
    -- ∀ over →
    have hj : d.just x ℓ = .allD (d.form x (d.left x (d.right x f)))
        (d.form x (d.right x (d.left x (d.left x f)))) := by simp only [just, htag, f]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hac, hk⟩, hkp⟩, hkq⟩, hkr⟩, hks⟩, hsq⟩, hA⟩, hB⟩, hK⟩, hM⟩ := h
    obtain ⟨ef, hpf, hrf⟩ := d.form_of_two x ht hf hk
    obtain ⟨ep, hqp⟩ := d.form_of_three x ht (by omega) hkp
    obtain ⟨eq, -, -⟩ := d.form_of_two x ht (by omega) hkq
    obtain ⟨er, -, hsr⟩ := d.form_of_two x ht (by omega) hkr
    obtain ⟨es, -⟩ := d.form_of_three x ht (by omega) hks
    have hcl := d.claim_root x ht hc hac hK
    rw [hA, hB, hM] at hcl
    rw [hj]
    simp only [FOL.lineOK, allDAx, Formula.lift]
    rw [ef, ep, eq, er, es, hsq, ← hcl]
    simp [rho]
  next htag =>
    -- modus ponens
    have hj : d.just x ℓ = .mp (d.fa x ℓ) (d.fb x ℓ) := by simp only [just, htag]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, hi⟩ := h
    obtain ⟨e, -, -⟩ := d.form_of_isImp x ht (hlow _ hb) hi
    rw [hj]
    simp only [FOL.lineOK, hget _ ha, hget _ hb, decide_eq_true_eq]
    exact e
  next htag =>
    -- generalization
    have hj : d.just x ℓ = .gen (d.fa x ℓ) := by simp only [just, htag]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hk⟩, hl⟩ := h
    obtain ⟨ef, -⟩ := d.form_of_three x ht hf hk
    rw [hj]
    simp only [FOL.lineOK, hget _ ha, decide_eq_true_eq]
    rw [ef, hl]
  next => simp at h

/-! ## The decoded derivation is checked -/

/-- The lines from `ℓ` on, `k` of them. -/
def decodeFrom (ℓ k : ℕ) : List (Formula × Just) :=
  (List.range' ℓ k).map fun i => (d.form x (d.fptr x i), d.just x i)

theorem checkDeriv_from (ht : d.tableOK x = true) (hc : d.claimsOK x = true) :
    ∀ (k ℓ : ℕ), (∀ i < ℓ + k, d.lineOK x i = true) →
      checkDeriv ((List.range ℓ).map fun i => d.form x (d.fptr x i)) (d.decodeFrom x ℓ k) = true
  | 0, ℓ, _ => by simp [decodeFrom, checkDeriv]
  | k + 1, ℓ, hl => by
    have hlow : ∀ i < ℓ, d.fptr x i < d.M := fun i hi => by
      have := hl i (by omega)
      simp only [FDims.lineOK, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    simp only [decodeFrom, List.range'_succ, List.map_cons, checkDeriv, Bool.and_eq_true]
    refine ⟨d.lineOK_lineOK x ht hc ℓ (hl ℓ (by omega)) _ (fun i hi => ?_) hlow, ?_⟩
    · simp [List.getElem?_range hi]
    · have := checkDeriv_from ht hc k (ℓ + 1) (fun i hi => hl i (by omega))
      simpa [decodeFrom, List.range_succ] using this

/-- **The decoded derivation passes the first-order `checkDeriv`.** -/
theorem encCheck_checkDeriv (h : d.encCheck x = true) : checkDeriv [] (d.decode x) = true := by
  simp only [encCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := d.checkDeriv_from x h.1.1 h.1.2 d.N 0 (fun i hi => h.2 i (by omega))
  simpa [decodeFrom, decode, List.range_eq_range'] using this

/-- **Every line's formula is provable.** -/
theorem encCheck_provable (h : d.encCheck x = true) {ℓ : ℕ} (hℓ : ℓ < d.N) :
    Provable (d.form x (d.fptr x ℓ)) := by
  refine checkDeriv_sound [] (d.decode x) (by simp) (d.encCheck_checkDeriv x h) _ ?_
  simp only [decode, List.map_map, List.mem_map, List.mem_range, Function.comp]
  exact ⟨ℓ, hℓ, rfl⟩

/-! ## A derivation of a given formula -/

/-- Node `n` holds the argument list `xs`. -/
def isArgs : List ℕ → ℕ → Bool
  | [], n => d.kind x n == 5
  | v :: vs, n => d.kind x n == 4 && d.left x n == v && isArgs vs (d.right x n)

/-- Node `n` holds the formula `φ`: a fixed chain of lookups along `φ`. -/
def isForm : Formula → ℕ → Bool
  | .atom r xs, n => d.kind x n == 0 && d.left x n == r && d.isArgs x xs (d.right x n)
  | .neg φ, n => d.kind x n == 1 && isForm φ (d.left x n)
  | .imp φ ψ, n => d.kind x n == 2 && isForm φ (d.left x n) && isForm ψ (d.right x n)
  | .all φ, n => d.kind x n == 3 && isForm φ (d.left x n)

/-- **A derivation of `φ`**: checked, at least one line, and the last line holds `φ`. -/
def encCheckFor (φ : Formula) : Bool :=
  d.encCheck x && decide (0 < d.N) && d.isForm x φ (d.fptr x (d.N - 1))

theorem args_of_isArgs (ht : d.tableOK x = true) :
    ∀ (xs : List ℕ) (n : ℕ), n < d.M → d.isArgs x xs n = true → d.args x n = xs
  | [], n, _, h => by
    simp only [isArgs, beq_iff_eq] at h
    exact d.args_of_ne x (by omega)
  | v :: vs, n, hn, h => by
    simp only [isArgs, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hk, hv⟩, hr⟩ := h
    obtain ⟨-, hrn, -⟩ := d.nodeOK_spec x (d.table_node x ht hn)
    have hrn := hrn (by omega)
    rw [d.args_cons x hk hrn, hv, args_of_isArgs ht vs _ (by omega) hr]

/-- In a checked table, a node that holds `φ` decodes to `φ`. -/
theorem form_of_isForm (ht : d.tableOK x = true) :
    ∀ (φ : Formula) (n : ℕ), n < d.M → d.isForm x φ n = true → d.form x n = φ := by
  intro φ
  induction φ with
  | atom r xs =>
    intro n hn h
    simp only [isForm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hk, hr⟩, ha⟩ := h
    obtain ⟨-, hrn, -⟩ := d.nodeOK_spec x (d.table_node x ht hn)
    rw [d.form_atom x hk, hr, d.args_of_isArgs x ht xs _ (by have := hrn (by omega); omega) ha]
  | neg φ ih =>
    intro n hn h
    simp only [isForm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hl, hr⟩ := d.table_below x ht hn (Or.inl h.1)
    rw [d.form_neg x h.1 hl hr, ih _ (by omega) h.2]
  | imp φ ψ ihφ ihψ =>
    intro n hn h
    simp only [isForm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hl, hr⟩ := d.table_below x ht hn (Or.inr (Or.inl h.1.1))
    rw [d.form_imp x h.1.1 hl hr, ihφ _ (by omega) h.1.2, ihψ _ (by omega) h.2]
  | all φ ih =>
    intro n hn h
    simp only [isForm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hl, hr⟩ := d.table_below x ht hn (Or.inr (Or.inr h.1))
    rw [d.form_all x h.1 hl hr, ih _ (by omega) h.2]

/-- **What the check for `φ` accepts proves `φ`.** -/
theorem encCheckFor_provable {φ : Formula} (h : d.encCheckFor x φ = true) : Provable φ := by
  simp only [encCheckFor, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hN⟩, hφ⟩ := h
  have hc' := hc
  simp only [encCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc'
  have hl := hc'.2 (d.N - 1) (by omega)
  simp only [FDims.lineOK, Bool.and_eq_true, decide_eq_true_eq] at hl
  have := d.encCheck_provable x hc (ℓ := d.N - 1) (by omega)
  rwa [d.form_of_isForm x hc'.1.1 φ _ hl.1 hφ] at this

/-- **And it is valid**, by soundness. -/
theorem encCheckFor_valid {φ : Formula} (h : d.encCheckFor x φ = true) : Valid φ :=
  soundness (d.encCheckFor_provable x h)

/-! ## Encoding -/

/-- The bits of a node table (kind, left, right), claims (`a, b, k`, mode, `y`, `c₁, c₂`) and
lines (pointer, tag, three fields). -/
def encode (nodes : List (ℕ × ℕ × ℕ)) (claims : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (lines : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : List Bool :=
  let b := Dims.bitsOf
  nodes.flatMap (fun n => b n.1 3 ++ b n.2.1 d.w ++ b n.2.2 d.w) ++
    claims.flatMap (fun c => b c.1 d.w ++ b c.2.1 d.w ++ b c.2.2.1 d.w ++ b c.2.2.2.1 1 ++
      b c.2.2.2.2.1 d.w ++ b c.2.2.2.2.2.1 d.w ++ b c.2.2.2.2.2.2 d.w) ++
    lines.flatMap fun l =>
      b l.1 d.w ++ b l.2.1 3 ++ b l.2.2.1 d.w ++ b l.2.2.2.1 d.w ++ b l.2.2.2.2 d.w

end FDims

/-! ## Example: `∀x P x → ∀x P x` -/

/-- 3-bit fields, 8 nodes, 7 claims, 4 lines. -/
def allIdDims : FDims := ⟨3, 8, 7, 4⟩

/-- The empty list, `[0]`, `P 0`, `∀ P 0`, `∀ P 0 → P 0`, `∀ (∀ P 0 → P 0)`, `∀ P 0 → ∀ P 0`,
and line 2's instance of `∀` over `→`. -/
def allIdNodes : List (ℕ × ℕ × ℕ) :=
  [(5, 0, 0), (4, 0, 0), (0, 0, 1), (3, 2, 0), (2, 3, 2), (3, 4, 0), (2, 3, 3), (2, 5, 6)]

/-- Claims 0–2: `P 0` instantiated with `0` (mode 1, `y = 0`): the empty list, `[0]`, `P 0`.
Claims 3–6: `∀ P 0` shifted up (mode 0): the empty list, `[0]` and `P 0` at depth 1, `∀ P 0`. -/
def allIdClaims : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 1, 0, 0, 0), (1, 1, 0, 1, 0, 0, 0), (2, 2, 0, 1, 0, 1, 0),
   (0, 0, 1, 0, 0, 0, 0), (1, 1, 1, 0, 0, 3, 0), (2, 2, 1, 0, 0, 4, 0), (3, 3, 0, 0, 0, 5, 0)]

/-- `∀`-elimination (claim 2), generalization of line 0, `∀` over `→` (claim 6), modus ponens from
lines 1 and 2. -/
def allIdLines : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4, 3, 2, 0, 0), (5, 6, 0, 0, 0), (7, 4, 6, 0, 0), (6, 5, 1, 2, 0)]

def allIdBits (n : ℕ) : Bool := (allIdDims.encode allIdNodes allIdClaims allIdLines).getD n false

theorem allIdBits_checkFor :
    allIdDims.encCheckFor allIdBits (.imp (.all (P 0)) (.all (P 0))) = true := by decide

theorem allId_provable_enc : Provable (.imp (.all (P 0)) (.all (P 0))) :=
  allIdDims.encCheckFor_provable allIdBits allIdBits_checkFor


/-- Claims 0–2 say instead that `P 0` instantiated with `1` is `P 0`: rejected, since the variable
`0` would become `1`. -/
def allIdBadClaims : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 1, 1, 0, 0), (1, 1, 0, 1, 1, 0, 0), (2, 2, 0, 1, 1, 1, 0),
   (0, 0, 1, 0, 0, 0, 0), (1, 1, 1, 0, 0, 3, 0), (2, 2, 1, 0, 0, 4, 0), (3, 3, 0, 0, 0, 5, 0)]

theorem allIdBad_rejected :
    allIdDims.encCheck (fun n => (allIdDims.encode allIdNodes allIdBadClaims allIdLines).getD n
      false) = false := by decide

end FOL
end Ant
