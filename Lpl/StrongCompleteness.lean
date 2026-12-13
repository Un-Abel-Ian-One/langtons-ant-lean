import Lpl.Translate

/-!
# Strong completeness: derivable from assumptions = follows from them

`Entails Γ f` (written `Γ ⊨ f`): every assignment that makes all of `Γ` true makes `f` true.
`Derives Γ f` (`Γ ⊢ f`) is derivability from the assumptions `Γ`. Completeness is the case
`Γ = ∅`; here the assumptions are general.

* **`strong_soundness`**: `Γ ⊢ f` implies `Γ ⊨ f`, for any `Γ`.
* **`derives_of_entails_list`**: for finitely many assumptions, listed in `L`: if `L ⊨ f`, then
  `f` (translated) can be derived from any assumptions that include `L` (translated). Fold `L`
  into the single formula `g₁ → (g₂ → … → f)`, a tautology, so provable by completeness; then
  modus ponens with each assumption.
* **`derives_iff_entails_finite`**: so for a finite set of assumptions, derivable and follows
  are the same thing, for every formula once translated (`Form.tr`), and for formulas built from
  `→` and `¬` as they stand (`derives_iff_entails_finite_impNeg`).

Standard axioms only.
-/

namespace Ant

/-- **Semantic consequence**: every assignment making all of `Γ` true makes `f` true. -/
def Entails (Γ : Set Form) (f : Form) : Prop :=
  ∀ x : ℕ → Bool, (∀ g ∈ Γ, g.eval x = true) → f.eval x = true

/-- **Strong soundness**: what is derived from `Γ` follows from `Γ`. -/
theorem strong_soundness {Γ : Set Form} {f : Form} (h : Derives Γ f) : Entails Γ f := by
  intro x hx
  induction h with
  | ax k a b c => rw [eval_subst]; exact schema_taut k _
  | hyp hf => exact hx _ hf
  | mp _ _ ihp ihpq =>
    simp only [Form.eval, ihp, Bool.not_true, Bool.false_or] at ihpq
    exact ihpq

/-- `g₁ → (g₂ → … → (gₖ → f))`. -/
def impChain : List Form → Form → Form
  | [], f => f
  | g :: L, f => .imp g (impChain L f)

theorem eval_impChain (x : ℕ → Bool) (f : Form) : ∀ L : List Form,
    (impChain L f).eval x = true ↔ ((∀ g ∈ L, g.eval x = true) → f.eval x = true)
  | [] => by simp [impChain]
  | g :: L => by
    rw [impChain, Form.eval, Bool.or_eq_true, eval_impChain x f L]
    cases hg : g.eval x <;> simp [hg]

theorem impChain_impNeg {f : Form} (hf : f.ImpNeg) : ∀ {L : List Form}, (∀ g ∈ L, g.ImpNeg) →
    (impChain L f).ImpNeg
  | [], _ => hf
  | g :: _, h => ⟨h g (List.mem_cons_self ..), impChain_impNeg hf fun g' hg' =>
      h g' (List.mem_cons_of_mem _ hg')⟩

/-- Peel the assumptions off a chain by modus ponens. -/
theorem derives_of_impChain {Γ : Set Form} {f : Form} : ∀ {L : List Form},
    (∀ g ∈ L, g ∈ Γ) → Derives Γ (impChain L f) → Derives Γ f
  | [], _, h => h
  | g :: _, hL, h => derives_of_impChain (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
      (Derives.mp (Derives.hyp (hL g (List.mem_cons_self ..))) h)

/-- **Strong completeness, finitely many assumptions**: if `f` follows from the formulas of `L`,
the translation of `f` can be derived from any assumptions that include their translations. -/
theorem derives_of_entails_list {Γ : Set Form} {L : List Form} {f : Form}
    (hL : ∀ g ∈ L, g.tr ∈ Γ) (h : Entails {g | g ∈ L} f) : Derives Γ f.tr := by
  have hc : Provable (impChain (L.map Form.tr) f.tr) := by
    refine completeness (impChain_impNeg f.tr_impNeg ?_) fun x => ?_
    · intro g hg
      obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
      exact g'.tr_impNeg
    · rw [eval_impChain]
      intro hx
      rw [Form.eval_tr]
      refine h x fun g hg => ?_
      rw [← Form.eval_tr]
      exact hx _ (List.mem_map_of_mem hg)
  refine derives_of_impChain ?_ (hc.derives)
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact hL g' hg'

/-- Soundness through the translation: what is derived from translated assumptions follows
from the original ones. -/
theorem entails_of_derives_tr {Γ : Set Form} {f : Form} (h : Derives (Form.tr '' Γ) f.tr) :
    Entails Γ f := by
  intro x hx
  rw [← Form.eval_tr]
  exact strong_soundness h x fun g ⟨g', hg', hgg'⟩ => hgg' ▸ (g'.eval_tr x).trans (hx g' hg')

/-- **Derivable = follows, for finitely many assumptions**, every formula translated. -/
theorem derives_iff_entails_finite {Γ : Set Form} (hΓ : Γ.Finite) (f : Form) :
    Derives (Form.tr '' Γ) f.tr ↔ Entails Γ f := by
  refine ⟨entails_of_derives_tr, fun h => ?_⟩
  obtain ⟨L, hL⟩ := hΓ.exists_finset_coe
  refine derives_of_entails_list (L := L.toList) (fun g hg => ⟨g, ?_, rfl⟩) ?_
  · rw [← hL]; simpa using hg
  · intro x hx
    exact h x fun g hg => hx g (by rw [← hL] at hg; simpa using hg)

/-- Assumptions built from `→` and `¬` are unchanged by the translation. -/
theorem tr_image_of_impNeg {Γ : Set Form} (hΓi : ∀ g ∈ Γ, g.ImpNeg) : Form.tr '' Γ = Γ := by
  ext g
  constructor
  · rintro ⟨g', hg', rfl⟩; rw [g'.tr_of_impNeg (hΓi g' hg')]; exact hg'
  · intro hg; exact ⟨g, hg, g.tr_of_impNeg (hΓi g hg)⟩

/-- For formulas built from `→` and `¬`, as they stand: `Γ ⊢ f ↔ Γ ⊨ f`, `Γ` finite. -/
theorem derives_iff_entails_finite_impNeg {Γ : Set Form} (hΓ : Γ.Finite)
    (hΓi : ∀ g ∈ Γ, g.ImpNeg) {f : Form} (hf : f.ImpNeg) : Derives Γ f ↔ Entails Γ f := by
  rw [← derives_iff_entails_finite hΓ f, tr_image_of_impNeg hΓi, f.tr_of_impNeg hf]

end Ant
