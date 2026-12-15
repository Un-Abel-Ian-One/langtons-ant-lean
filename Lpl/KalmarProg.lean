import Lpl.DerivBuild
import Lpl.Kalmar

/-!
# Kalmár's lemma as a program

`kalmar` (`Lpl/Kalmar.lean`) shows that, from the literals of `f`'s variables under an
assignment `x`, `f` can be derived if it is true under `x`, and `¬f` if it is false. Here the
same induction becomes a program: **`kalmarD x f`** builds that derivation, row `x` of `f`'s
truth table turned into a proof, with the toolkit of `Lpl/DerivBuild.lean`:

* a variable: its literal, an assumption;
* `¬f`, with `f` true: `f`, then `f → ¬¬f`; with `f` false: the derivation of `¬f` itself;
* `f → g`, with `f` false: `¬f`, then `¬f → (f → g)`; with `g` true: `g`, then `g → (f → g)`
  (K); with `f` true and `g` false: `f`, `¬g`, and `f → (¬g → ¬(f → g))`.

**`kalmarD_proves`**: for a formula built from `→` and `¬`, and any assumptions containing the
literals of its variables, `kalmarD x f` is a checked derivation of `f.signed x`.

Standard axioms only.
-/

namespace Ant

/-- An instance of K: `a → (b → a)`. -/
def kD (a b : Form) : List (Form × HJust) := [(.imp a (.imp b a), .ax 0 a b a)]

theorem kD_proves (Γ : List Form) (a b : Form) : Proves Γ (kD a b) (.imp a (.imp b a)) := by
  simp [kD, Proves, checkFrom, hlineOK, schema, axK, fA, fB, Form.subst, sub3]

/-- **Kalmár's lemma as a program**: a derivation of `f` (if true under `x`) or `¬f` (if false)
from the literals of `f`'s variables. -/
def kalmarD (x : ℕ → Bool) : Form → List (Form × HJust)
  | .var n => [(lit x n, .hyp)]
  | .neg f =>
    if f.eval x then mpD (kalmarD x f) (dnIntroD f) (.neg (.neg f)) else kalmarD x f
  | .imp f g =>
    if f.eval x then
      if g.eval x then mpD (kalmarD x g) (kD g f) (.imp f g)
      else mpD (kalmarD x g) (mpD (kalmarD x f) (impNegImpD f g) (.imp (.neg g) (.neg (.imp f g))))
        (.neg (.imp f g))
    else mpD (kalmarD x f) (negImpAnyD f g) (.imp f g)
  | .and _ _ => []
  | .or _ _ => []

/-- **Kalmár's lemma, built**: from any assumptions containing the literals of `f`'s variables,
`kalmarD x f` is a checked derivation of `f.signed x`. -/
theorem kalmarD_proves (x : ℕ → Bool) (Γ : List Form) : ∀ (f : Form), f.ImpNeg →
    (∀ n ∈ f.vars, lit x n ∈ Γ) → Proves Γ (kalmarD x f) (f.signed x)
  | .var n, _, h => Proves.hyp (h n (by simp [Form.vars]))
  | .neg f, hf, h => by
    have ih := kalmarD_proves x Γ f hf (by simpa [Form.vars] using h)
    cases hfx : f.eval x
    · have ih' : Proves Γ (kalmarD x f) (.neg f) := by simpa [Form.signed, hfx] using ih
      simpa [kalmarD, Form.signed, Form.eval, hfx] using ih'
    · have ih' : Proves Γ (kalmarD x f) f := by simpa [Form.signed, hfx] using ih
      simpa [kalmarD, Form.signed, Form.eval, hfx] using ih'.mp (dnIntroD_proves Γ f)
  | .imp f g, hfg, h => by
    have ihf := kalmarD_proves x Γ f hfg.1 (fun n hn => h n (by simp [Form.vars, hn]))
    have ihg := kalmarD_proves x Γ g hfg.2 (fun n hn => h n (by simp [Form.vars, hn]))
    cases hfx : f.eval x
    · have hf' : Proves Γ (kalmarD x f) (.neg f) := by simpa [Form.signed, hfx] using ihf
      simpa [kalmarD, Form.signed, Form.eval, hfx] using hf'.mp (negImpAnyD_proves Γ f g)
    · have hf' : Proves Γ (kalmarD x f) f := by simpa [Form.signed, hfx] using ihf
      cases hgx : g.eval x
      · have hg' : Proves Γ (kalmarD x g) (.neg g) := by simpa [Form.signed, hgx] using ihg
        simpa [kalmarD, Form.signed, Form.eval, hfx, hgx] using
          hg'.mp (hf'.mp (impNegImpD_proves Γ f g))
      · have hg' : Proves Γ (kalmarD x g) g := by simpa [Form.signed, hgx] using ihg
        simpa [kalmarD, Form.signed, Form.eval, hfx, hgx] using hg'.mp (kD_proves Γ g f)
  | .and _ _, hf, _ => hf.elim
  | .or _ _, hf, _ => hf.elim

/-! ## Example -/

/-- Row "A false, B true" of `(A → B) → (¬B → ¬A)`, turned into a derivation from the literals
`¬A` and `B`. -/
def kalmarExample : List (Form × HJust) :=
  kalmarD (fun n => n == 1) (.imp (.imp fA fB) (.imp (.neg fB) (.neg fA)))

theorem kalmarExample_checks :
    checkFrom [.neg fA, fB] [] kalmarExample = true ∧
    (kalmarExample.map Prod.fst).getLast? = some (.imp (.imp fA fB) (.imp (.neg fB) (.neg fA))) :=
  by decide +kernel

end Ant
