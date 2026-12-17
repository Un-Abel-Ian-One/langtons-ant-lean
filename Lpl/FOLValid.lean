import Lpl.FOLCompleteness
import Lpl.FOLAnt

/-!
# Consequences of completeness: valid = provable = decided = accepted by an ant

* **`valid_iff_ant`**: a first-order formula is valid exactly when some ant layout, of width at
  least 3, has an input on which the ant ends on the head of sink 1: the first-order version of
  `tautology_iff_ant`.
* **`decideM_iff_provable`**: for monadic formulas, the decision procedure of `Lpl/Monadic.lean`
  says `true` exactly when the formula is provable, so **monadic provability is decidable**;
  **`monadic_iff_ant`**: and exactly when an ant accepts it.

Beyond the standard axioms, the statements about the ant use only the fixed gadget facts of
`Lpl/Final.lean`.
-/

namespace Ant
namespace FOL

/-- **Valid = accepted by an ant.** -/
theorem valid_iff_ant {φ : Formula} :
    Valid φ ↔ ∃ (d : FDims) (_ : 3 ≤ d.w) (xs : List Bool),
      (d.antEnd φ xs).pos = (d.sinkOut φ 1).trans :=
  provable_iff_valid.symm.trans provable_iff_ant

/-- **Monadic provability is decidable**: the procedure says `true` exactly when the monadic
formula is provable. -/
theorem decideM_iff_provable {φ : Formula} (hm : φ.monadic = true) :
    decideM φ = true ↔ Provable φ :=
  (decideM_iff hm).trans provable_iff_valid.symm

/-- **For monadic formulas: decided = accepted by an ant.** -/
theorem monadic_iff_ant {φ : Formula} (hm : φ.monadic = true) :
    decideM φ = true ↔ ∃ (d : FDims) (_ : 3 ≤ d.w) (xs : List Bool),
      (d.antEnd φ xs).pos = (d.sinkOut φ 1).trans :=
  (decideM_iff_provable hm).trans provable_iff_ant

/-- Example: `∀x (P x → Q x) → (∀x P x → ∀x Q x)` is provable, found by deciding it. -/
theorem allImp_provable :
    Provable (.imp (.all (.imp (P 0) (Q 0))) (.imp (.all (P 0)) (.all (Q 0)))) :=
  (decideM_iff_provable rfl).1 (by decide)

end FOL
end Ant
