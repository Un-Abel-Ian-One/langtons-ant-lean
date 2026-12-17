import Lpl.Monadic
import Lpl.Kalmar

/-!
# Tools for the completeness theorem: tautologies, renaming, fresh variables

* **`provable_ofForm`**: a propositional proof (`Lpl/Hilbert.lean`) of `f` gives a first-order proof
  of every instance `ofForm σ f`.
* **`taut_provable`**: every first-order formula that is a tautology, reading its atoms and its
  `∀`-formulas as propositional letters (`evalP`), is provable. Its propositional skeleton
  (`skel`) is a tautology, so provable by propositional completeness (`Lpl/Kalmar.lean`).
* **`Provable.rename`**: provability is closed under renaming the free variables.
* **`rename_congr`**: a renaming only matters on the free variables (below `fb`).
* **`gen_fresh`**: generalization on a fresh variable. If `l →* ψ[c]` is provable and `c` is not
  free in `l` or `∀ ψ`, then `l →* ∀ ψ` is provable (`l →* χ` is `l₁ → (l₂ → … → χ)`).

Standard axioms only.
-/

namespace Ant
namespace FOL

/-! ## Propositional proofs give first-order proofs -/

theorem ofForm_subst (σ : ℕ → Formula) (τ : ℕ → Form) : ∀ f : Form,
    ofForm σ (f.subst τ) = ofForm (fun n => ofForm σ (τ n)) f
  | .var n => rfl
  | .neg f => by simp only [Form.subst, ofForm, ofForm_subst σ τ f]
  | .and f g => by simp only [Form.subst, ofForm, ofForm_subst σ τ f, ofForm_subst σ τ g]
  | .or f g => by simp only [Form.subst, ofForm, ofForm_subst σ τ f, ofForm_subst σ τ g]
  | .imp f g => by simp only [Form.subst, ofForm, ofForm_subst σ τ f, ofForm_subst σ τ g]

/-- **A propositional proof gives first-order proofs of all its instances.** -/
theorem provable_ofForm (σ : ℕ → Formula) {f : Form} (h : Ant.Provable f) :
    Provable (ofForm σ f) := by
  induction h with
  | ax k a b c =>
    rw [ofForm_subst]
    have := Provable.prop k (ofForm σ a) (ofForm σ b) (ofForm σ c)
    fin_cases k <;>
      simpa [propAx, schema, axK, axS, axCP, ofForm, sub3, Ant.sub3, fA, fB, fC] using this
  | mp _ _ ih1 ih2 => exact Provable.mp ih1 ih2

/-! ## Tautologies -/

/-- Truth of `φ` when its atoms and `∀`-formulas get the truth values `x`. -/
def evalP (x : Formula → Bool) : Formula → Bool
  | .neg φ => !evalP x φ
  | .imp φ ψ => !evalP x φ || evalP x ψ
  | φ => x φ

/-- The atoms and `∀`-formulas of `φ`, outside any `∀`. -/
def primes : Formula → List Formula
  | .neg φ => primes φ
  | .imp φ ψ => primes φ ++ primes ψ
  | φ => [φ]

/-- The propositional skeleton: atoms and `∀`-formulas become letters, numbered by `L`. -/
def skel (L : List Formula) : Formula → Form
  | .neg φ => .neg (skel L φ)
  | .imp φ ψ => .imp (skel L φ) (skel L ψ)
  | φ => .var (L.idxOf φ)

theorem skel_impNeg (L : List Formula) : ∀ φ, (skel L φ).ImpNeg
  | .atom _ _ => trivial
  | .all _ => trivial
  | .neg φ => skel_impNeg L φ
  | .imp φ ψ => ⟨skel_impNeg L φ, skel_impNeg L ψ⟩

theorem eval_skel (L : List Formula) (y : ℕ → Bool) : ∀ φ,
    (skel L φ).eval y = evalP (fun p => y (L.idxOf p)) φ
  | .atom _ _ => rfl
  | .all _ => rfl
  | .neg φ => by simp only [skel, Form.eval, evalP, eval_skel L y φ]
  | .imp φ ψ => by simp only [skel, Form.eval, evalP, eval_skel L y φ, eval_skel L y ψ]

theorem ofForm_skel (L : List Formula) : ∀ φ, (∀ p ∈ primes φ, p ∈ L) →
    ofForm (fun n => L.getD n (.atom 0 [])) (skel L φ) = φ
  | .atom r xs, h => by
    have hm := h (.atom r xs) (by simp [primes])
    simp [skel, ofForm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (List.idxOf_lt_length_of_mem hm), List.getElem_idxOf]
  | .all φ, h => by
    have hm := h (.all φ) (by simp [primes])
    simp [skel, ofForm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (List.idxOf_lt_length_of_mem hm), List.getElem_idxOf]
  | .neg φ, h => by
    simp only [skel, ofForm, ofForm_skel L φ (fun p hp => h p (by simpa [primes] using hp))]
  | .imp φ ψ, h => by
    simp only [skel, ofForm, ofForm_skel L φ (fun p hp => h p (by simp [primes, hp])),
      ofForm_skel L ψ (fun p hp => h p (by simp [primes, hp]))]

/-- **Every tautology is provable.** -/
theorem taut_provable {φ : Formula} (h : ∀ x, evalP x φ = true) : Provable φ := by
  have hp := completeness (skel_impNeg (primes φ) φ)
    (fun y => by rw [eval_skel]; exact h _)
  have := provable_ofForm (fun n => (primes φ).getD n (.atom 0 [])) hp
  rwa [ofForm_skel _ φ (fun p hp => hp)] at this

/-! ## Chains of implications -/

/-- `l →* χ`: `l₁ → (l₂ → … → χ)`. -/
def chain (l : List Formula) (χ : Formula) : Formula := l.foldr .imp χ

theorem evalP_chain (x : Formula → Bool) (l : List Formula) (χ : Formula) :
    evalP x (chain l χ) = (!(l.all (evalP x)) || evalP x χ) := by
  induction l with
  | nil => simp [chain]
  | cons h l ih =>
    simp only [chain, List.foldr_cons, evalP, List.all_cons] at ih ⊢
    rw [ih]; cases evalP x h <;> simp

/-! ## Renaming -/

theorem up_comp (σ ρ : ℕ → ℕ) : up σ ∘ up ρ = up (σ ∘ ρ) := by
  funext n; cases n <;> rfl

theorem rename_rename : ∀ (φ : Formula) (ρ σ : ℕ → ℕ),
    (φ.rename ρ).rename σ = φ.rename (σ ∘ ρ)
  | .atom r xs, ρ, σ => by simp [Formula.rename, List.map_map]
  | .neg φ, ρ, σ => by simp [Formula.rename, rename_rename φ]
  | .imp φ ψ, ρ, σ => by simp [Formula.rename, rename_rename φ, rename_rename ψ]
  | .all φ, ρ, σ => by simp [Formula.rename, rename_rename φ, up_comp]

theorem up_id : up id = id := by funext n; cases n <;> rfl

theorem rename_id : ∀ φ : Formula, φ.rename id = φ
  | .atom r xs => by simp [Formula.rename]
  | .neg φ => by simp [Formula.rename, rename_id φ]
  | .imp φ ψ => by simp [Formula.rename, rename_id φ, rename_id ψ]
  | .all φ => by simp [Formula.rename, up_id, rename_id φ]

theorem rename_ofForm (τ : ℕ → Formula) (ρ : ℕ → ℕ) : ∀ f : Form,
    (ofForm τ f).rename ρ = ofForm (fun n => (τ n).rename ρ) f
  | .var n => rfl
  | .neg f => by simp only [ofForm, Formula.rename, rename_ofForm τ ρ f]
  | .and f g => by simp only [ofForm, Formula.rename, rename_ofForm τ ρ f, rename_ofForm τ ρ g]
  | .or f g => by simp only [ofForm, Formula.rename, rename_ofForm τ ρ f, rename_ofForm τ ρ g]
  | .imp f g => by simp only [ofForm, Formula.rename, rename_ofForm τ ρ f, rename_ofForm τ ρ g]

theorem rename_propAx (k : Fin 3) (a b c : Formula) (ρ : ℕ → ℕ) :
    (propAx k a b c).rename ρ = propAx k (a.rename ρ) (b.rename ρ) (c.rename ρ) := by
  rw [propAx, rename_ofForm, propAx]
  congr 1
  funext n
  simp only [sub3]
  split_ifs <;> rfl

theorem rename_allEAx (φ : Formula) (y : ℕ) (ρ : ℕ → ℕ) :
    (allEAx φ y).rename ρ = allEAx (φ.rename (up ρ)) (ρ y) := by
  simp only [allEAx, Formula.rename, rename_rename]
  congr 2
  funext n; cases n <;> rfl

theorem rename_allDAx (φ ψ : Formula) (ρ : ℕ → ℕ) :
    (allDAx φ ψ).rename ρ = allDAx (φ.rename ρ) (ψ.rename (up ρ)) := by
  simp only [allDAx, Formula.rename, Formula.lift, rename_rename]
  congr 4

/-- **Provability is closed under renaming the free variables.** -/
theorem Provable.rename {φ : Formula} (h : Provable φ) : ∀ ρ : ℕ → ℕ, Provable (φ.rename ρ) := by
  induction h with
  | prop k a b c => intro ρ; rw [rename_propAx]; exact Provable.prop _ _ _ _
  | allE φ y => intro ρ; rw [rename_allEAx]; exact Provable.allE _ _
  | allD φ ψ => intro ρ; rw [rename_allDAx]; exact Provable.allD _ _
  | mp _ _ ih1 ih2 => intro ρ; exact Provable.mp (ih1 ρ) (ih2 ρ)
  | gen _ ih => intro ρ; exact Provable.gen (ih (up ρ))

/-- **A renaming only matters on the free variables.** -/
theorem rename_congr : ∀ (φ : Formula) (ρ σ : ℕ → ℕ), (∀ i < φ.fb, ρ i = σ i) →
    φ.rename ρ = φ.rename σ
  | .atom r xs, ρ, σ, h => by
    simp only [Formula.rename, Formula.atom.injEq, true_and]
    exact List.map_congr_left fun x hx => h x (lt_fb_atom hx)
  | .neg φ, ρ, σ, h => by simp only [Formula.rename, rename_congr φ ρ σ h]
  | .imp φ ψ, ρ, σ, h => by
    simp only [Formula.fb] at h
    simp only [Formula.rename, rename_congr φ ρ σ (fun i hi => h i (by omega)),
      rename_congr ψ ρ σ (fun i hi => h i (by omega))]
  | .all φ, ρ, σ, h => by
    simp only [Formula.fb] at h
    simp only [Formula.rename]
    rw [rename_congr φ (up ρ) (up σ) (fun i hi => by
      cases i with
      | zero => rfl
      | succ j => simp only [up, h j (by omega)])]

theorem rename_chain (l : List Formula) (χ : Formula) (ρ : ℕ → ℕ) :
    (chain l χ).rename ρ = chain (l.map (·.rename ρ)) (χ.rename ρ) := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    simp only [chain, List.foldr_cons, List.map_cons, Formula.rename] at ih ⊢
    rw [ih]

/-! ## Generalization on a fresh variable -/

/-- From `A → (h → B)` and `B → C`, `A → (h → C)`. -/
theorem compose {A h B C : Formula} (h1 : Provable (.imp A (.imp h B)))
    (h2 : Provable (.imp B C)) : Provable (.imp A (.imp h C)) := by
  have t : Provable (.imp (.imp A (.imp h B)) (.imp (.imp B C) (.imp A (.imp h C)))) :=
    taut_provable fun x => by
      simp only [evalP]; cases evalP x A <;> cases evalP x h <;> cases evalP x B <;>
        cases evalP x C <;> rfl
  exact Provable.mp h2 (Provable.mp h1 t)

/-- `∀ (l↑ →* ψ) → (l →* ∀ ψ)`, by `∀` over `→` for each hypothesis. -/
theorem all_chain (ψ : Formula) : ∀ l : List Formula,
    Provable (.imp (.all (chain (l.map Formula.lift) ψ)) (chain l (.all ψ)))
  | [] => taut_provable fun x => by simp [chain, evalP]
  | h :: l => by
    have := compose (Provable.allD h (chain (l.map Formula.lift) ψ)) (all_chain ψ l)
    simpa [chain, allDAx] using this

/-- **Generalization on a fresh variable**: if `l →* ψ[c]` is provable and `c` is not free in `l`
or in `∀ ψ`, then `l →* ∀ ψ` is provable. -/
theorem gen_fresh {l : List Formula} {ψ : Formula} {c : ℕ} (hl : ∀ h ∈ l, h.fb ≤ c)
    (hψ : (Formula.all ψ).fb ≤ c) (h : Provable (chain l (ψ.rename (inst c)))) :
    Provable (chain l (.all ψ)) := by
  let ρ : ℕ → ℕ := fun n => if n < c then n + 1 else if n = c then 0 else n
  have h1 := h.rename ρ
  rw [rename_chain, rename_rename] at h1
  have e1 : l.map (·.rename ρ) = l.map Formula.lift := by
    apply List.map_congr_left
    intro g hg
    rw [Formula.lift]
    apply rename_congr
    intro i hi
    have := hl g hg
    simp only [ρ, show i < c by omega, ↓reduceIte, Nat.succ_eq_add_one]
  have e2 : ψ.rename (ρ ∘ inst c) = ψ := by
    conv_rhs => rw [← rename_id ψ]
    apply rename_congr
    intro i hi
    simp only [Formula.fb] at hψ
    cases i with
    | zero => simp [ρ, inst]
    | succ j => simp only [Function.comp, inst, ρ, show j < c by omega, ↓reduceIte, id]
  rw [e1, e2] at h1
  exact Provable.mp (Provable.gen h1) (all_chain ψ l)

end FOL
end Ant
