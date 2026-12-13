import Lpl.Hilbert

/-!
# The deduction theorem, and new lemmas

* `Derives Γ f`: `f` can be derived from the assumptions `Γ`, using instances of K, S and CP and
  modus ponens. With no assumptions it is provability (`derives_empty_iff`). More assumptions
  never hurt (`Derives.weaken`).
* **`deduction`**: if `Q` can be derived from `Γ` together with `P`, then `P → Q` can be derived
  from `Γ` alone. The proof is the classic induction over derivations, using K, S and
  `⊢ P → P` (`provable_id`). `deduction_iff` adds the easy converse.
* New lemmas, each found by reasoning from assumptions and then discharging them with the
  deduction theorem:
  * **`hyp_syllogism`**: `⊢ (A → B) → ((B → C) → (A → C))`;
  * **`dn_elim`**: `⊢ ¬¬A → A` (from K and two instances of CP);
  * **`dn_intro`**: `⊢ A → ¬¬A` (from `dn_elim` and CP).

All of them, for every choice of formulas `A`, `B`, `C`. By soundness each is a tautology.

Standard axioms only.
-/

namespace Ant

/-- **Derivability from assumptions.** -/
inductive Derives (Γ : Set Form) : Form → Prop
  | ax (k : Fin 3) (a b c : Form) : Derives Γ ((schema k).subst (sub3 a b c))
  | hyp {f : Form} : f ∈ Γ → Derives Γ f
  | mp {p q : Form} : Derives Γ p → Derives Γ (.imp p q) → Derives Γ q

/-- Instances of K and S, spelled out. -/
theorem Derives.K (Γ : Set Form) (a b : Form) : Derives Γ (.imp a (.imp b a)) :=
  Derives.ax 0 a b a

theorem Derives.S (Γ : Set Form) (a b c : Form) :
    Derives Γ (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c))) :=
  Derives.ax 1 a b c

theorem Derives.CP (Γ : Set Form) (a b : Form) :
    Derives Γ (.imp (.imp (.neg b) (.neg a)) (.imp a b)) :=
  Derives.ax 2 a b a

/-- **More assumptions never hurt.** -/
theorem Derives.weaken {Γ Δ : Set Form} (hΓΔ : Γ ⊆ Δ) {f : Form} (h : Derives Γ f) :
    Derives Δ f := by
  induction h with
  | ax k a b c => exact Derives.ax k a b c
  | hyp hf => exact Derives.hyp (hΓΔ hf)
  | mp _ _ ihp ihpq => exact Derives.mp ihp ihpq

theorem derives_of_provable {f : Form} (h : Provable f) (Γ : Set Form) : Derives Γ f := by
  induction h with
  | ax k a b c => exact Derives.ax k a b c
  | mp _ _ ihp ihpq => exact Derives.mp ihp ihpq

/-- With no assumptions, derivability is provability. -/
theorem derives_empty_iff (f : Form) : Derives ∅ f ↔ Provable f := by
  refine ⟨fun h => ?_, fun h => derives_of_provable h ∅⟩
  induction h with
  | ax k a b c => exact Provable.ax k a b c
  | hyp hf => exact absurd hf (Set.notMem_empty _)
  | mp _ _ ihp ihpq => exact Provable.mp ihp ihpq

/-- **The deduction theorem.** -/
theorem deduction {Γ : Set Form} {P Q : Form} (h : Derives (insert P Γ) Q) :
    Derives Γ (.imp P Q) := by
  induction h with
  | ax k a b c =>
    exact Derives.mp (Derives.ax k a b c) (Derives.K Γ _ P)
  | hyp hf =>
    rcases Set.mem_insert_iff.1 hf with rfl | hf
    · exact derives_of_provable (provable_id _) Γ
    · exact Derives.mp (Derives.hyp hf) (Derives.K Γ _ P)
  | @mp r q _ _ ihr ihrq =>
    -- from `P → R` and `P → (R → Q)`, S gives `P → Q`
    exact Derives.mp ihr (Derives.mp ihrq (Derives.S Γ P r q))

/-- The converse: from `P → Q`, assuming `P` gives `Q`. -/
theorem undeduction {Γ : Set Form} {P Q : Form} (h : Derives Γ (.imp P Q)) :
    Derives (insert P Γ) Q :=
  Derives.mp (Derives.hyp (Set.mem_insert P Γ)) (h.weaken (Set.subset_insert P Γ))

theorem deduction_iff (Γ : Set Form) (P Q : Form) :
    Derives Γ (.imp P Q) ↔ Derives (insert P Γ) Q :=
  ⟨undeduction, deduction⟩

/-! ## New lemmas -/

/-- **Hypothetical syllogism**: `⊢ (A → B) → ((B → C) → (A → C))`. From the assumptions
`A → B`, `B → C` and `A`, two uses of modus ponens give `C`; then discharge all three. -/
theorem hyp_syllogism (A B C : Form) :
    Provable (.imp (.imp A B) (.imp (.imp B C) (.imp A C))) := by
  rw [← derives_empty_iff]
  apply deduction; apply deduction; apply deduction
  have hA : Derives (insert A (insert (.imp B C) (insert (.imp A B) ∅))) A :=
    Derives.hyp (by simp)
  have hAB : Derives (insert A (insert (.imp B C) (insert (.imp A B) ∅))) (.imp A B) :=
    Derives.hyp (by simp)
  have hBC : Derives (insert A (insert (.imp B C) (insert (.imp A B) ∅))) (.imp B C) :=
    Derives.hyp (by simp)
  exact Derives.mp (Derives.mp hA hAB) hBC

/-- **Double-negation elimination**: `⊢ ¬¬A → A`. Assuming `¬¬A`:
`¬¬¬¬A → ¬¬A` (K), then `¬A → ¬¬¬A` (CP), then `¬¬A → A` (CP), then `A`. -/
theorem dn_elim (A : Form) : Provable (.imp (.neg (.neg A)) A) := by
  rw [← derives_empty_iff]
  apply deduction
  have h0 : Derives (insert (.neg (.neg A)) ∅) (.neg (.neg A)) := Derives.hyp (by simp)
  have h1 : Derives (insert (.neg (.neg A)) ∅)
      (.imp (.neg (.neg (.neg (.neg A)))) (.neg (.neg A))) :=
    Derives.mp h0 (Derives.K _ _ _)
  have h2 : Derives (insert (.neg (.neg A)) ∅) (.imp (.neg A) (.neg (.neg (.neg A)))) :=
    Derives.mp h1 (Derives.CP _ (.neg A) (.neg (.neg (.neg A))))
  have h3 : Derives (insert (.neg (.neg A)) ∅) (.imp (.neg (.neg A)) A) :=
    Derives.mp h2 (Derives.CP _ (.neg (.neg A)) A)
  exact Derives.mp h0 h3

/-- **Double-negation introduction**: `⊢ A → ¬¬A`, from `¬¬¬A → ¬A` (`dn_elim`) and CP. -/
theorem dn_intro (A : Form) : Provable (.imp A (.neg (.neg A))) :=
  Provable.mp (dn_elim (.neg A)) (by
    have := Provable.ax 2 A (.neg (.neg A)) A
    exact this)

/-- By soundness, every new lemma is a tautology. -/
theorem new_lemmas_tautologies (A B C : Form) (x : ℕ → Bool) :
    (Form.imp (.imp A B) (.imp (.imp B C) (.imp A C))).eval x = true ∧
      (Form.imp (.neg (.neg A)) A).eval x = true ∧ (Form.imp A (.neg (.neg A))).eval x = true :=
  ⟨soundness (hyp_syllogism A B C) x, soundness (dn_elim A) x, soundness (dn_intro A) x⟩

end Ant
