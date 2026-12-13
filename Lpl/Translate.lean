import Lpl.Kalmar

/-!
# `∧` and `∨` by translation: provable = tautology for every formula

The Hilbert system (K, S, CP) speaks only about `→` and `¬`. The other connectives are
translated into them, as abbreviations:

* `A ∧ B` becomes `¬(A → ¬B)`;
* `A ∨ B` becomes `¬A → B`.

`Form.tr` translates every connective of a formula, all the way down. The system itself is not
changed: no axioms are added, so `Provable`, the derivation checker and the optimality
certificates are untouched.

* **`Form.eval_tr`**: a formula and its translation are true under the same assignments.
* **`Form.tr_impNeg`**: the translation uses only `→` and `¬`, and **`Form.tr_of_impNeg`**: it
  leaves formulas that already do unchanged.
* **`provable_tr_iff`**: for **every** formula `f`, the translation of `f` is provable exactly
  when `f` is a tautology.
* **`provable_tr_iff_collapse`**: and exactly when the ant's checker for `f` collapses to the
  single leaf "true".
* **`six_axioms_provable`**: so all six formulas of `Lpl/Axioms.lean`, excluded middle and
  `(A ∧ (A → B)) → B` included, are provable once translated.

Standard axioms only.
-/

namespace Ant

/-- Translate `∧` and `∨` into `→` and `¬`: `A ∧ B` is `¬(A → ¬B)`, `A ∨ B` is `¬A → B`. -/
def Form.tr : Form → Form
  | .var n => .var n
  | .neg f => .neg f.tr
  | .and f g => .neg (.imp f.tr (.neg g.tr))
  | .or f g => .imp (.neg f.tr) g.tr
  | .imp f g => .imp f.tr g.tr

/-- The translation uses only `→` and `¬`. -/
theorem Form.tr_impNeg : ∀ f : Form, f.tr.ImpNeg
  | .var _ => trivial
  | .neg f => f.tr_impNeg
  | .and f g => ⟨f.tr_impNeg, g.tr_impNeg⟩
  | .or f g => ⟨f.tr_impNeg, g.tr_impNeg⟩
  | .imp f g => ⟨f.tr_impNeg, g.tr_impNeg⟩

/-- **The translation means the same**: under every assignment. -/
theorem Form.eval_tr (x : ℕ → Bool) : ∀ f : Form, f.tr.eval x = f.eval x
  | .var _ => rfl
  | .neg f => by simp [Form.tr, Form.eval, f.eval_tr x]
  | .and f g => by
    simp only [Form.tr, Form.eval, f.eval_tr x, g.eval_tr x]
    cases f.eval x <;> cases g.eval x <;> rfl
  | .or f g => by
    simp only [Form.tr, Form.eval, f.eval_tr x, g.eval_tr x]
    cases f.eval x <;> cases g.eval x <;> rfl
  | .imp f g => by simp [Form.tr, Form.eval, f.eval_tr x, g.eval_tr x]

/-- Formulas built from `→` and `¬` are their own translations. -/
theorem Form.tr_of_impNeg : ∀ f : Form, f.ImpNeg → f.tr = f
  | .var _, _ => rfl
  | .neg f, h => by simp [Form.tr, f.tr_of_impNeg h]
  | .and _ _, h => h.elim
  | .or _ _, h => h.elim
  | .imp f g, h => by simp [Form.tr, f.tr_of_impNeg h.1, g.tr_of_impNeg h.2]

/-- **Provable = tautology, for every formula**: the translation of `f` is provable exactly when
`f` is true under every assignment. -/
theorem provable_tr_iff (f : Form) : Provable f.tr ↔ ∀ x, f.eval x = true := by
  rw [provable_iff_tautology f.tr_impNeg]
  simp only [Form.eval_tr]

/-- **Provable = the ant's checker collapses to "true"**, for every formula. -/
theorem provable_tr_iff_collapse (f : Form) :
    Provable f.tr ↔ f.checker.memCollapse (fun _ => none) = .leaf true :=
  (provable_tr_iff f).trans (tautology_iff_memCollapse f)

/-- **All six formulas of `Lpl/Axioms.lean`**, K, S, double negation, excluded middle,
contraposition and `(A ∧ (A → B)) → B`, are provable once translated. -/
theorem six_axioms_provable : ∀ f ∈ [axK, axS, axDN, axEM, axCP, axMP], Provable f.tr := by
  intro f hf
  rw [provable_tr_iff]
  intro x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [axK, axS, axDN, axEM, axCP, axMP, fA, fB, fC, Form.eval] <;>
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- **Excluded middle**, `⊢ A ∨ ¬A` (translated: `¬A → ¬A`), for every formula `A`. -/
theorem excluded_middle (A : Form) : Provable (Form.or A (.neg A)).tr :=
  provable_id _

end Ant
