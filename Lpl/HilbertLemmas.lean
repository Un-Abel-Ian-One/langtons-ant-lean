import Lpl.Deduction

/-!
# Four more lemmas, towards completeness

Kalmár's proof that every tautology is provable needs seven lemmas about `→` and `¬`. Three are
already in hand: `dn_elim`, `dn_intro`, and CP itself (an axiom). Here are the other four, each
for every choice of formulas `A`, `B`, easiest first:

* **`neg_imp_any`**: `⊢ ¬A → (A → B)`: a contradiction implies anything;
* **`contrapose`**: `⊢ (A → B) → (¬B → ¬A)`: contraposition, the converse direction of CP;
* **`imp_neg_imp`**: `⊢ A → (¬B → ¬(A → B))`: a true `A` and a false `B` make `A → B` false;
* **`imp_cases`**: `⊢ (A → B) → ((¬A → B) → B)`: proof by cases on `A`.

Each is found by reasoning from assumptions and discharging them with the deduction theorem. By
soundness each is a tautology (`kalmar_lemmas_tautologies`).

Standard axioms only.
-/

namespace Ant

/-- A proved formula can be used inside any derivation from assumptions. -/
theorem Provable.derives {f : Form} (h : Provable f) {Γ : Set Form} : Derives Γ f :=
  derives_of_provable h Γ

/-- Modus ponens with a proved implication. -/
theorem Derives.mpp {Γ : Set Form} {p q : Form} (hp : Derives Γ p) (h : Provable (.imp p q)) :
    Derives Γ q :=
  Derives.mp hp h.derives

/-- **A contradiction implies anything**: `⊢ ¬A → (A → B)`. Assuming `¬A` and `A`: K turns `¬A`
into `¬B → ¬A`, CP turns that into `A → B`, and modus ponens with `A` gives `B`. -/
theorem neg_imp_any (A B : Form) : Provable (.imp (.neg A) (.imp A B)) := by
  rw [← derives_empty_iff]
  apply deduction; apply deduction
  have hA : Derives (insert A (insert (.neg A) ∅)) A := Derives.hyp (by simp)
  have hnA : Derives (insert A (insert (.neg A) ∅)) (.neg A) := Derives.hyp (by simp)
  have h1 : Derives (insert A (insert (.neg A) ∅)) (.imp (.neg B) (.neg A)) :=
    Derives.mp hnA (Derives.K _ _ _)
  exact Derives.mp hA (Derives.mp h1 (Derives.CP _ A B))

/-- **Contraposition**: `⊢ (A → B) → (¬B → ¬A)`. Assuming `A → B`, the chain
`¬¬A → A → B → ¬¬B` gives `¬¬A → ¬¬B`, and CP turns that into `¬B → ¬A`. -/
theorem contrapose (A B : Form) : Provable (.imp (.imp A B) (.imp (.neg B) (.neg A))) := by
  rw [← derives_empty_iff]
  apply deduction
  have h : Derives (insert (.imp A B) ∅) (.imp (.neg (.neg A)) (.neg (.neg B))) := by
    apply deduction
    have hnnA : Derives (insert (.neg (.neg A)) (insert (.imp A B) ∅)) (.neg (.neg A)) :=
      Derives.hyp (by simp)
    have hAB : Derives (insert (.neg (.neg A)) (insert (.imp A B) ∅)) (.imp A B) :=
      Derives.hyp (by simp)
    exact ((hnnA.mpp (dn_elim A)).mp hAB).mpp (dn_intro B)
  exact Derives.mp h (Derives.CP _ (.neg B) (.neg A))

/-- **A true `A` and a false `B` make `A → B` false**: `⊢ A → (¬B → ¬(A → B))`. Assuming `A`,
modus ponens gives `(A → B) → B`, and contraposition turns that into `¬B → ¬(A → B)`. -/
theorem imp_neg_imp (A B : Form) : Provable (.imp A (.imp (.neg B) (.neg (.imp A B)))) := by
  rw [← derives_empty_iff]
  apply deduction
  have h : Derives (insert A ∅) (.imp (.imp A B) B) := by
    apply deduction
    exact Derives.mp (p := A) (Derives.hyp (by simp)) (Derives.hyp (by simp))
  exact h.mpp (contrapose _ _)

/-- **Proof by cases**: `⊢ (A → B) → ((¬A → B) → B)`. Assume `A → B` and `¬A → B`. Under the
further assumption `¬B`, contraposition gives both `¬A` and `¬¬A`, so anything follows, in
particular `¬(A → A)`. Discharging `¬B` gives `¬B → ¬(A → A)`; CP turns that into
`(A → A) → B`, and `⊢ A → A` gives `B`. -/
theorem imp_cases (A B : Form) : Provable (.imp (.imp A B) (.imp (.imp (.neg A) B) B)) := by
  rw [← derives_empty_iff]
  apply deduction; apply deduction
  have h : Derives (insert (.imp (.neg A) B) (insert (.imp A B) ∅))
      (.imp (.neg B) (.neg (.imp A A))) := by
    apply deduction
    have hnB : Derives (insert (.neg B) (insert (.imp (.neg A) B) (insert (.imp A B) ∅)))
        (.neg B) := Derives.hyp (by simp)
    have hAB : Derives (insert (.neg B) (insert (.imp (.neg A) B) (insert (.imp A B) ∅)))
        (.imp A B) := Derives.hyp (by simp)
    have hnAB : Derives (insert (.neg B) (insert (.imp (.neg A) B) (insert (.imp A B) ∅)))
        (.imp (.neg A) B) := Derives.hyp (by simp)
    have hnA := hnB.mp (hAB.mpp (contrapose A B))
    have hnnA := hnB.mp (hnAB.mpp (contrapose (.neg A) B))
    exact hnA.mp (hnnA.mpp (neg_imp_any (.neg A) (.neg (.imp A A))))
  exact (provable_id A).derives.mp (h.mp (Derives.CP _ (.imp A A) B))

/-- By soundness, each of the four lemmas is a tautology. -/
theorem kalmar_lemmas_tautologies (A B : Form) (x : ℕ → Bool) :
    (Form.imp (.neg A) (.imp A B)).eval x = true ∧
      (Form.imp (.imp A B) (.imp (.neg B) (.neg A))).eval x = true ∧
      (Form.imp A (.imp (.neg B) (.neg (.imp A B)))).eval x = true ∧
      (Form.imp (.imp A B) (.imp (.imp (.neg A) B) B)).eval x = true :=
  ⟨soundness (neg_imp_any A B) x, soundness (contrapose A B) x, soundness (imp_neg_imp A B) x,
    soundness (imp_cases A B) x⟩

end Ant
