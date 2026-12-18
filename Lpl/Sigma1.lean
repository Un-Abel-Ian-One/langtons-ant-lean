import Lpl.FOLValid

/-!
# Σ₁-completeness: every true Σ₁ sentence of arithmetic is provable

Arithmetic in the first-order logic of `Lpl/FOL.lean`, which has relation symbols of any arity
but no function symbols and no built-in equality. So the language is relational:

| symbol | arity | meaning in ℕ |
|---|---|---|
| `E` (0) | 2 | `x = y` |
| `Z` (1) | 1 | `x = 0` |
| `S` (2) | 2 | `y = x + 1` |
| `A` (3) | 3 | `x + y = z` |
| `M` (4) | 3 | `x · y = z` |
| `L` (5) | 2 | `x ≤ y` |

**The theory `Qp`** is a finite list of axioms, all true in ℕ: `E` is an equivalence and a
congruence; zero exists and is unique and no successor; successor is total, functional and
injective; the recursion equations of `+` and `·` with functionality (Robinson's Q, written with
relations); and four facts about `≤`: `x ≤ 0 → x = 0`, `x ≤ y + 1 → x ≤ y ∨ x = y + 1`,
`x ≤ x`, `x ≤ y → x ≤ y + 1`.

**Δ₀** formulas are built from atoms (with their right arities) by `¬`, `→` and bounded
quantifiers `∀ x ≤ y`; **Σ₁** formulas are Δ₀ formulas behind existential quantifiers.

The proof is semantic. In every model of `Qp` the numerals `num n` (zero, and successors) form a
copy of ℕ: relations between numerals are those of ℕ (`E_num`, `A_num`, …), and everything below
a numeral is (up to `E`) a numeral (`L_num_below`). So Δ₀ formulas mean the same in the model as
in ℕ (`delta0_absolute`), and true Σ₁ formulas stay true (`sigma1_up`). Hence
**`sigma1_valid`**: for a true Σ₁ sentence `φ`, the formula `Qp → φ` is valid, and by the
completeness theorem **`sigma1_complete`**: it is provable. Two consequences:

* **`pi1_principle`**: if `Qp` does not prove a Σ₁ sentence `σ`, then `σ` is false in ℕ, so the
  Π₁ sentence `¬σ` is true. A Π₁ statement ("every `n` passes a check") that cannot be refuted
  is true. This is why the Riemann hypothesis, which is equivalent to a Π₁ statement, cannot be
  independent of a theory containing `Qp` and false.
* **`sigma1_ant`**: for every true Σ₁ sentence there is an input on which Langton's ant, running
  the first-order checker of `Lpl/FOLAnt.lean`, accepts a proof of it from `Qp`.

Standard axioms, apart from the gadget facts behind `sigma1_ant` (as for every layout theorem).
-/

namespace Ant
namespace FOL
namespace Arith

/-! ## The language -/

def E (a b : ℕ) : Formula := .atom 0 [a, b]
def Z (a : ℕ) : Formula := .atom 1 [a]
def S (a b : ℕ) : Formula := .atom 2 [a, b]
def A (a b c : ℕ) : Formula := .atom 3 [a, b, c]
def Mu (a b c : ℕ) : Formula := .atom 4 [a, b, c]
def L (a b : ℕ) : Formula := .atom 5 [a, b]

/-- `∃`, `∧`, `∨` as abbreviations. -/
def ex (φ : Formula) : Formula := .neg (.all (.neg φ))
def and' (φ ψ : Formula) : Formula := .neg (.imp φ (.neg ψ))
def or' (φ ψ : Formula) : Formula := .imp (.neg φ) ψ

/-- The relations of ℕ. -/
def natRel : ℕ → List ℕ → Prop
  | 0, [a, b] => a = b
  | 1, [a] => a = 0
  | 2, [a, b] => b = a + 1
  | 3, [a, b, c] => a + b = c
  | 4, [a, b, c] => a * b = c
  | 5, [a, b] => a ≤ b
  | _, _ => False

/-- **The standard model.** -/
abbrev stdN : Str := ⟨ℕ, natRel⟩

/-! ## The theory -/

/-- The axioms (variables are de Bruijn indices: under `∀∀`, index 1 is the outer variable). -/
def axioms : List Formula :=
  [ -- equality: an equivalence
    .all (E 0 0),
    .all (.all (.imp (E 1 0) (E 0 1))),
    .all (.all (.all (.imp (E 2 1) (.imp (E 1 0) (E 2 0))))),
    -- congruence: replace one argument by an `E`-equal one (the new value is variable 0)
    .all (.all (.imp (E 1 0) (.imp (Z 1) (Z 0)))),
    .all (.all (.all (.imp (E 2 0) (.imp (S 2 1) (S 0 1))))),
    .all (.all (.all (.imp (E 1 0) (.imp (S 2 1) (S 2 0))))),
    .all (.all (.all (.all (.imp (E 3 0) (.imp (A 3 2 1) (A 0 2 1)))))),
    .all (.all (.all (.all (.imp (E 2 0) (.imp (A 3 2 1) (A 3 0 1)))))),
    .all (.all (.all (.all (.imp (E 1 0) (.imp (A 3 2 1) (A 3 2 0)))))),
    .all (.all (.all (.all (.imp (E 3 0) (.imp (Mu 3 2 1) (Mu 0 2 1)))))),
    .all (.all (.all (.all (.imp (E 2 0) (.imp (Mu 3 2 1) (Mu 3 0 1)))))),
    .all (.all (.all (.all (.imp (E 1 0) (.imp (Mu 3 2 1) (Mu 3 2 0)))))),
    .all (.all (.all (.imp (E 2 0) (.imp (L 2 1) (L 0 1))))),
    .all (.all (.all (.imp (E 1 0) (.imp (L 2 1) (L 2 0))))),
    -- zero and successor
    ex (Z 0),
    .all (.all (.imp (Z 1) (.imp (Z 0) (E 1 0)))),
    .all (ex (S 1 0)),
    .all (.all (.all (.imp (S 2 1) (.imp (S 2 0) (E 1 0))))),
    .all (.all (.all (.all (.imp (S 3 2) (.imp (S 1 0) (.imp (E 2 0) (E 3 1))))))),
    .all (.all (.imp (Z 1) (.neg (S 0 1)))),
    -- addition and multiplication
    .all (.all (.imp (Z 0) (A 1 0 1))),
    .all (.all (.all (.all (.all (.imp (S 3 2) (.imp (A 4 3 1) (.imp (S 1 0) (A 4 2 0)))))))),
    .all (.all (.all (.all (.imp (A 3 2 1) (.imp (A 3 2 0) (E 1 0)))))),
    .all (.all (.imp (Z 0) (Mu 1 0 0))),
    .all (.all (.all (.all (.all (.imp (S 3 2) (.imp (Mu 4 3 1) (.imp (A 1 4 0) (Mu 4 2 0)))))))),
    .all (.all (.all (.all (.imp (Mu 3 2 1) (.imp (Mu 3 2 0) (E 1 0)))))),
    -- order
    .all (.all (.imp (Z 0) (.imp (L 1 0) (E 1 0)))),
    .all (.all (.all (.imp (S 1 0) (.imp (L 2 0) (or' (L 2 1) (E 2 0)))))),
    .all (L 0 0),
    .all (.all (.all (.imp (S 1 0) (.imp (L 2 1) (L 2 0))))) ]

/-- The conjunction of a list. -/
def conj : List Formula → Formula
  | [] => .imp (E 0 0) (E 0 0)
  | φ :: l => and' φ (conj l)

/-- **The theory `Qp`**, as one formula. -/
def Qp : Formula := conj axioms

theorem realize_conj (M : Str) (v : ℕ → M.α) :
    ∀ l : List Formula, Realize M v (conj l) ↔ ∀ φ ∈ l, Realize M v φ
  | [] => by simp [conj, Realize]
  | φ :: l => by
    simp only [conj, and', Realize, realize_conj M v l, List.mem_cons, forall_eq_or_imp]
    tauto

/-! ## Models of `Qp` -/

section Model

variable (M : Str)

def Eq' (a b : M.α) : Prop := M.rel 0 [a, b]
def Zr (a : M.α) : Prop := M.rel 1 [a]
def Sc (a b : M.α) : Prop := M.rel 2 [a, b]
def Ad (a b c : M.α) : Prop := M.rel 3 [a, b, c]
def Ml (a b c : M.α) : Prop := M.rel 4 [a, b, c]
def Le (a b : M.α) : Prop := M.rel 5 [a, b]

/-- What the axioms say about a structure. -/
structure IsModel : Prop where
  refl : ∀ a, Eq' M a a
  symm : ∀ a b, Eq' M a b → Eq' M b a
  trans : ∀ a b c, Eq' M a b → Eq' M b c → Eq' M a c
  cZ : ∀ a b, Eq' M a b → Zr M a → Zr M b
  cS1 : ∀ a b c, Eq' M a c → Sc M a b → Sc M c b
  cS2 : ∀ a b c, Eq' M b c → Sc M a b → Sc M a c
  cA1 : ∀ a b c d, Eq' M a d → Ad M a b c → Ad M d b c
  cA2 : ∀ a b c d, Eq' M b d → Ad M a b c → Ad M a d c
  cA3 : ∀ a b c d, Eq' M c d → Ad M a b c → Ad M a b d
  cM1 : ∀ a b c d, Eq' M a d → Ml M a b c → Ml M d b c
  cM2 : ∀ a b c d, Eq' M b d → Ml M a b c → Ml M a d c
  cM3 : ∀ a b c d, Eq' M c d → Ml M a b c → Ml M a b d
  cL1 : ∀ a b c, Eq' M a c → Le M a b → Le M c b
  cL2 : ∀ a b c, Eq' M b c → Le M a b → Le M a c
  zero : ∃ a, Zr M a
  zero_uniq : ∀ a b, Zr M a → Zr M b → Eq' M a b
  succ : ∀ a, ∃ b, Sc M a b
  succ_fun : ∀ a b c, Sc M a b → Sc M a c → Eq' M b c
  succ_inj : ∀ a b c d, Sc M a b → Sc M c d → Eq' M b d → Eq' M a c
  zero_ne_succ : ∀ a b, Zr M a → ¬ Sc M b a
  add_zero : ∀ a z, Zr M z → Ad M a z a
  add_succ : ∀ a b b' w w', Sc M b b' → Ad M a b w → Sc M w w' → Ad M a b' w'
  add_fun : ∀ a b c d, Ad M a b c → Ad M a b d → Eq' M c d
  mul_zero : ∀ a z, Zr M z → Ml M a z z
  mul_succ : ∀ a b b' w u, Sc M b b' → Ml M a b w → Ad M w a u → Ml M a b' u
  mul_fun : ∀ a b c d, Ml M a b c → Ml M a b d → Eq' M c d
  le_zero : ∀ a z, Zr M z → Le M a z → Eq' M a z
  le_succ : ∀ a b b', Sc M b b' → Le M a b' → Le M a b ∨ Eq' M a b'
  le_refl : ∀ a, Le M a a
  le_step : ∀ a b b', Sc M b b' → Le M a b → Le M a b'

/-- **A structure satisfying `Qp` is a model.** -/
theorem isModel_of_realize {v : ℕ → M.α} (h : Realize M v Qp) : IsModel M := by
  rw [Qp, realize_conj] at h
  have ax : ∀ φ ∈ axioms, Realize M v φ := h
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at ax
  simp only [Realize, E, Z, S, A, Mu, L, ex, or', List.map, scons, not_forall, not_not]
    at ax
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩ := ax
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27,
    fun a b b' hs hl => by have := h28 a b b' hs hl; tauto, h29, h30⟩

/-- **ℕ is a model of `Qp`.** -/
theorem std_realize (v : ℕ → stdN.α) : Realize stdN v Qp := by
  rw [Qp, realize_conj]
  intro φ hφ
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
  simp only [Realize, E, Z, S, A, Mu, L, ex, or', List.map, scons, stdN, natRel] <;>
  first
  | exact fun h => h 0 rfl
  | (intro x h; exact h (x + 1) (by omega))
  | omega
  | (intros; omega)
  | (intros; subst_vars; simp [Nat.mul_succ])

variable {M}

/-! ## The numerals -/

/-- The `n`-th numeral of a model: zero, and successors. -/
noncomputable def num (hM : IsModel M) : ℕ → M.α
  | 0 => Classical.choose hM.zero
  | n + 1 => Classical.choose (hM.succ (num hM n))

variable (hM : IsModel M)

theorem num_zero : Zr M (num hM 0) := Classical.choose_spec hM.zero

theorem num_succ (n : ℕ) : Sc M (num hM n) (num hM (n + 1)) :=
  Classical.choose_spec (hM.succ (num hM n))

/-- `E` between numerals is equality of numbers. -/
theorem E_num : ∀ m n, Eq' M (num hM m) (num hM n) ↔ m = n := by
  intro m n
  constructor
  · intro h
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => rfl
      | succ n =>
        exact absurd (num_succ hM n)
          (hM.zero_ne_succ _ _ (hM.cZ _ _ h (num_zero hM)))
    | succ m ih =>
      cases n with
      | zero =>
        exact absurd (num_succ hM m)
          (hM.zero_ne_succ _ _ (hM.cZ _ _ (hM.symm _ _ h) (num_zero hM)))
      | succ n =>
        have := hM.succ_inj _ _ _ _ (num_succ hM m) (num_succ hM n) h
        rw [ih n this]
  · rintro rfl; exact hM.refl _

theorem Z_num (n : ℕ) : Zr M (num hM n) ↔ n = 0 := by
  constructor
  · intro h
    exact (E_num hM n 0).1 (hM.zero_uniq _ _ h (num_zero hM))
  · rintro rfl; exact num_zero hM

theorem S_num (m n : ℕ) : Sc M (num hM m) (num hM n) ↔ n = m + 1 := by
  constructor
  · intro h
    exact (E_num hM n (m + 1)).1 (hM.succ_fun _ _ _ h (num_succ hM m))
  · rintro rfl; exact num_succ hM m

theorem A_num_add (a b : ℕ) : Ad M (num hM a) (num hM b) (num hM (a + b)) := by
  induction b with
  | zero => exact hM.add_zero _ _ (num_zero hM)
  | succ b ih => exact hM.add_succ _ _ _ _ _ (num_succ hM b) ih (num_succ hM (a + b))

theorem A_num (a b c : ℕ) : Ad M (num hM a) (num hM b) (num hM c) ↔ a + b = c := by
  constructor
  · intro h
    exact ((E_num hM _ _).1 (hM.add_fun _ _ _ _ (A_num_add hM a b) h))
  · rintro rfl; exact A_num_add hM a b

theorem M_num_mul (a b : ℕ) : Ml M (num hM a) (num hM b) (num hM (a * b)) := by
  induction b with
  | zero => exact hM.mul_zero _ _ (num_zero hM)
  | succ b ih =>
    exact hM.mul_succ _ _ _ _ _ (num_succ hM b) ih (by rw [Nat.mul_succ]; exact A_num_add hM _ _)

theorem M_num (a b c : ℕ) : Ml M (num hM a) (num hM b) (num hM c) ↔ a * b = c := by
  constructor
  · intro h
    exact ((E_num hM _ _).1 (hM.mul_fun _ _ _ _ (M_num_mul hM a b) h))
  · rintro rfl; exact M_num_mul hM a b

/-- **Everything below a numeral is a numeral.** -/
theorem L_num_below (x : M.α) : ∀ b, Le M x (num hM b) → ∃ a ≤ b, Eq' M x (num hM a) := by
  intro b
  induction b with
  | zero => exact fun h => ⟨0, le_rfl, hM.le_zero _ _ (num_zero hM) h⟩
  | succ b ih =>
    intro h
    rcases hM.le_succ _ _ _ (num_succ hM b) h with h | h
    · obtain ⟨a, ha, he⟩ := ih h
      exact ⟨a, by omega, he⟩
    · exact ⟨b + 1, le_rfl, h⟩

theorem L_num (a b : ℕ) : Le M (num hM a) (num hM b) ↔ a ≤ b := by
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := L_num_below hM _ b h
    rw [(E_num hM a c).1 he]; exact hc
  · intro h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    induction k with
    | zero => exact hM.le_refl _
    | succ k ih => exact hM.le_step _ _ _ (num_succ hM (a + k)) (ih (by omega))

end Model

/-! ## Δ₀ and Σ₁ -/

/-- An atom with its right arity. -/
def WF : ℕ → List ℕ → Prop
  | 0, [_, _] => True
  | 1, [_] => True
  | 2, [_, _] => True
  | 3, [_, _, _] => True
  | 4, [_, _, _] => True
  | 5, [_, _] => True
  | _, _ => False

/-- **Δ₀ formulas**: well-formed atoms, `¬`, `→`, and `∀ x ≤ y` (`∀ (L 0 (k+1) → φ)`, the bound
`y` being the free variable `k` outside). -/
inductive Delta0 : Formula → Prop
  | atom {r : ℕ} {xs : List ℕ} : WF r xs → Delta0 (.atom r xs)
  | neg {φ : Formula} : Delta0 φ → Delta0 (.neg φ)
  | imp {φ ψ : Formula} : Delta0 φ → Delta0 ψ → Delta0 (.imp φ ψ)
  | ball (k : ℕ) {φ : Formula} : Delta0 φ → Delta0 (.all (.imp (L 0 (k + 1)) φ))

/-- **Σ₁ formulas**: Δ₀ formulas behind existential quantifiers. -/
inductive Sigma1 : Formula → Prop
  | delta0 {φ : Formula} : Delta0 φ → Sigma1 φ
  | ex {φ : Formula} : Sigma1 φ → Sigma1 (ex φ)

section Absolute

variable {M : Str} (hM : IsModel M)
include hM

/-- Well-formed atoms respect `E` (one argument at a time, so all at once). -/
theorem atom_congr {r : ℕ} {xs : List ℕ} (hw : WF r xs) {v w : ℕ → M.α}
    (h : ∀ i, Eq' M (v i) (w i)) : M.rel r (xs.map v) → M.rel r (xs.map w) := by
  match r, xs, hw with
  | 0, [a, b], _ =>
    intro hr
    exact hM.trans _ _ _ (hM.symm _ _ (h a)) (hM.trans _ _ _ hr (h b))
  | 1, [a], _ => exact hM.cZ _ _ (h a)
  | 2, [a, b], _ => exact fun hr => hM.cS2 _ _ _ (h b) (hM.cS1 _ _ _ (h a) hr)
  | 3, [a, b, c], _ =>
    exact fun hr => hM.cA3 _ _ _ _ (h c) (hM.cA2 _ _ _ _ (h b) (hM.cA1 _ _ _ _ (h a) hr))
  | 4, [a, b, c], _ =>
    exact fun hr => hM.cM3 _ _ _ _ (h c) (hM.cM2 _ _ _ _ (h b) (hM.cM1 _ _ _ _ (h a) hr))
  | 5, [a, b], _ => exact fun hr => hM.cL2 _ _ _ (h b) (hM.cL1 _ _ _ (h a) hr)

/-- **Δ₀ formulas respect `E`.** -/
theorem delta0_congr {φ : Formula} (hφ : Delta0 φ) :
    ∀ {v w : ℕ → M.α}, (∀ i, Eq' M (v i) (w i)) → (Realize M v φ ↔ Realize M w φ) := by
  induction hφ with
  | atom hw =>
    intro v w h
    exact ⟨atom_congr hM hw h, atom_congr hM hw fun i => hM.symm _ _ (h i)⟩
  | neg _ ih => intro v w h; simp only [Realize, ih h]
  | imp _ _ ih1 ih2 => intro v w h; simp only [Realize, ih1 h, ih2 h]
  | ball k _ ih =>
    intro v w h
    have hs : ∀ a, ∀ i, Eq' M (scons a v i) (scons a w i) := by
      intro a i; cases i with
      | zero => exact hM.refl a
      | succ i => exact h i
    simp only [Realize, L, List.map, scons]
    exact forall_congr' fun a => imp_congr
      ⟨atom_congr hM (r := 5) (xs := [0, k + 1]) trivial (hs a),
        atom_congr hM (r := 5) (xs := [0, k + 1]) trivial fun i => hM.symm _ _ (hs a i)⟩
      (ih (hs a))

theorem num_scons (n : ℕ) (v : ℕ → ℕ) : num hM ∘ scons n v = scons (num hM n) (num hM ∘ v) := by
  funext i; cases i <;> rfl

/-- **Δ₀ truth is absolute**: on numerals, a model of `Qp` and ℕ agree. -/
theorem delta0_absolute {φ : Formula} (hφ : Delta0 φ) :
    ∀ v : ℕ → ℕ, Realize M (num hM ∘ v) φ ↔ Realize stdN v φ := by
  induction hφ with
  | @atom r xs hw =>
    intro v
    simp only [Realize]
    match r, xs, hw with
    | 0, [a, b], _ => exact E_num hM _ _
    | 1, [a], _ => exact Z_num hM _
    | 2, [a, b], _ => exact S_num hM _ _
    | 3, [a, b, c], _ => exact A_num hM _ _ _
    | 4, [a, b, c], _ => exact M_num hM _ _ _
    | 5, [a, b], _ => exact L_num hM _ _
  | neg _ ih => intro v; simp only [Realize, ih v]
  | imp _ _ ih1 ih2 => intro v; simp only [Realize, ih1 v, ih2 v]
  | @ball k φ hφ ih =>
    intro v
    simp only [Realize, L, List.map, scons, Function.comp]
    constructor
    · intro h n hn
      have := h (num hM n) ((L_num hM n (v k)).2 hn)
      rw [← num_scons] at this
      exact (ih (scons n v)).1 this
    · intro h a ha
      obtain ⟨n, hn, he⟩ := L_num_below hM a (v k) ha
      have h1 := (ih (scons n v)).2 (h n hn)
      rw [num_scons] at h1
      refine (delta0_congr hM hφ fun i => ?_).2 h1
      cases i with
      | zero => exact he
      | succ i => exact hM.refl _

/-- **True Σ₁ formulas stay true** in every model of `Qp`, on numerals. -/
theorem sigma1_up {φ : Formula} (hφ : Sigma1 φ) :
    ∀ v : ℕ → ℕ, Realize stdN v φ → Realize M (num hM ∘ v) φ := by
  induction hφ with
  | delta0 h => intro v hv; exact (delta0_absolute hM h v).2 hv
  | ex _ ih =>
    intro v hv
    simp only [ex, Realize, not_forall, not_not] at hv ⊢
    obtain ⟨n, hn⟩ := hv
    exact ⟨num hM n, by rw [← num_scons]; exact ih _ hn⟩

end Absolute

/-! ## Closed formulas -/

/-- A formula's truth depends only on the variables below `fb`. -/
theorem realize_fb_congr (M : Str) : ∀ (φ : Formula) (v w : ℕ → M.α),
    (∀ i < φ.fb, v i = w i) → (Realize M v φ ↔ Realize M w φ)
  | .atom r xs, v, w, h => by
    simp only [Realize]
    rw [List.map_congr_left fun x hx => h x (lt_fb_atom hx)]
  | .neg φ, v, w, h => by
    simp only [Realize, realize_fb_congr M φ v w (fun i hi => h i (by simpa [Formula.fb]))]
  | .imp φ ψ, v, w, h => by
    simp only [Realize,
      realize_fb_congr M φ v w (fun i hi => h i (by simp [Formula.fb]; omega)),
      realize_fb_congr M ψ v w (fun i hi => h i (by simp [Formula.fb]; omega))]
  | .all φ, v, w, h => by
    simp only [Realize]
    refine forall_congr' fun a => realize_fb_congr M φ _ _ fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i (by simp [Formula.fb]; omega)

/-! ## Σ₁-completeness -/

/-- **`Qp → φ` is valid for every true Σ₁ sentence `φ`.** -/
theorem sigma1_valid {φ : Formula} (hφ : Sigma1 φ) (hc : φ.fb = 0)
    (ht : Realize stdN (fun _ => 0) φ) : Valid (.imp Qp φ) := by
  intro M w hQ
  have hM := isModel_of_realize M hQ
  have := sigma1_up hM hφ _ ht
  exact (realize_fb_congr M φ _ _ fun i hi => by omega).1 this

/-- **Σ₁-completeness**: every true Σ₁ sentence is provable from `Qp`. -/
theorem sigma1_complete {φ : Formula} (hφ : Sigma1 φ) (hc : φ.fb = 0)
    (ht : Realize stdN (fun _ => 0) φ) : Provable (.imp Qp φ) :=
  provable_iff_valid.2 (sigma1_valid hφ hc ht)

/-- **The Π₁ principle**: if `Qp` does not prove the Σ₁ sentence `σ`, then `σ` is false in ℕ,
that is, the Π₁ sentence `¬σ` is true. A Π₁ statement that `Qp` cannot refute is true. -/
theorem pi1_principle {σ : Formula} (hσ : Sigma1 σ) (hc : σ.fb = 0)
    (hn : ¬ Provable (.imp Qp σ)) : Realize stdN (fun _ => 0) (.neg σ) :=
  fun ht => hn (sigma1_complete hσ hc ht)

/-- **The ant accepts a proof of every true Σ₁ sentence**: there is a layout and an input on which
the ant, running the first-order checker, ends on the head of sink 1, on an encoded derivation of
`Qp → φ`. -/
theorem sigma1_ant {φ : Formula} (hφ : Sigma1 φ) (hc : φ.fb = 0)
    (ht : Realize stdN (fun _ => 0) φ) :
    ∃ (d : FDims) (_ : 3 ≤ d.w) (xs : List Bool),
      (d.antEnd (.imp Qp φ) xs).pos = (d.sinkOut (.imp Qp φ) 1).trans :=
  valid_iff_ant.1 (sigma1_valid hφ hc ht)

/-! ## An example -/

/-- "Some nonzero `x` has `x · x = x + x`": `∃ x y z, x·x = y ∧ x+x = z ∧ y = z ∧ x ≠ 0`. -/
def twoSq : Formula :=
  ex (ex (ex (and' (Mu 2 2 1) (and' (A 2 2 0) (and' (E 1 0) (.neg (Z 2)))))))

theorem twoSq_sigma1 : Sigma1 twoSq := by
  refine .ex (.ex (.ex (.delta0 ?_)))
  exact .neg (.imp (.atom trivial) (.neg (.neg (.imp (.atom trivial) (.neg (.neg
    (.imp (.atom trivial) (.neg (.neg (.atom trivial))))))))))

theorem twoSq_true : Realize stdN (fun _ => 0) twoSq := by
  simp only [twoSq, ex, and', Realize, Mu, A, E, Z, List.map, scons, stdN, natRel,
    not_forall, not_not]
  exact ⟨2, 4, 4, rfl, rfl, rfl, by decide⟩

/-- **`Qp` proves it**, by Σ₁-completeness. -/
theorem twoSq_provable : Provable (.imp Qp twoSq) :=
  sigma1_complete twoSq_sigma1 rfl twoSq_true

/-- **And the ant accepts a proof of it.** -/
theorem twoSq_ant : ∃ (d : FDims) (_ : 3 ≤ d.w) (xs : List Bool),
    (d.antEnd (.imp Qp twoSq) xs).pos = (d.sinkOut (.imp Qp twoSq) 1).trans :=
  sigma1_ant twoSq_sigma1 rfl twoSq_true

end Arith
end FOL
end Ant
