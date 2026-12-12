import Lpl.Spacing

/-!
# A barrier: the verdict is not a linear function of the grid

The colours live in 𝔽₂ (`Ant.lean`), so a finite grid is a vector over 𝔽₂: the finite sets of
black cells, added by symmetric difference `S ∆ T` (cell-wise addition of colours). The
simplest possible "shortcut" to the ant's fate would be a **linear readout**: a map
`ψ : Finset Pos → ZMod 2` with `ψ (S ∆ T) = ψ S + ψ T`, so that the final highway runs
south-east exactly when `ψ` of the starting grid, plus a constant, is `1`.

`no_linear_readout`: **there is no such readout.** Four grids from the two-input AND layout
(`two_var_checker`) add up to zero in 𝔽₂, so any linear readout sums to `0` over them, but their
verdicts (AND: three south-west, one south-east) sum to `1`.

The same holds for any readout that factors through an abelian group `A` and a homomorphism
`A →+ ZMod 2`, since the composite is again linear. This is the input-side counterpart of
`abelian_readout_trivial` (abelian quotients of `G` cannot see a highway's cycle). It is a
barrier for the highway conjecture: since the ant computes every Boolean function
(`every_function`), any proof of the conjecture has to allow the highway's direction to depend
on the grid in ways no counting or parity argument can follow.
-/

namespace Ant

/-- The starting grid of the AND layout on input `(a, b)`, seed included. -/
def andGrid (a b : Bool) : Finset Pos := (seed.addBlack ((layout2 8).black (input2 a b))).black

/-- The four AND grids add up to zero over 𝔽₂: every cell is black in an even number of them. -/
theorem andGrid_sum :
    symmDiff (symmDiff (andGrid false false) (andGrid false true))
      (symmDiff (andGrid true false) (andGrid true true)) = ∅ := by
  decide +kernel

/-- Function 8 of `tt2` is AND. -/
theorem tt2_and (a b : Bool) : (tt2 8).eval (input2 a b) = (a && b) := by
  cases a <;> cases b <;> decide

/-- **No linear readout predicts the verdict.** For any map `ψ` from grids to 𝔽₂ that is linear
for symmetric difference, and any constant `k`, it is false that every grid (written next to the
seed) whose ant ends on a period-104 highway runs south-east exactly when `ψ` of the grid plus
`k` is `1`. -/
theorem no_linear_readout (ψ : Finset Pos → ZMod 2)
    (hψ : ∀ S T, ψ (symmDiff S T) = ψ S + ψ T) (k : ZMod 2) :
    ¬ ∀ (E : Finset Pos) (T : ℕ), IsHighway (seed.addBlack E) T 104 →
      ((run (T + 104) (seed.addBlack E)).pos - (run T (seed.addBlack E)).pos = shiftSE ↔
        ψ (seed.addBlack E).black + k = 1) := by
  intro h
  -- On each AND grid, `ψ` plus `k` is the AND of the inputs.
  have val : ∀ a b : Bool, ψ (andGrid a b) + k = if (a && b) then 1 else 0 := by
    intro a b
    obtain ⟨T, hH, hiff⟩ := two_var_checker 8 a b
    have h2 := (h _ T hH).symm.trans hiff
    rw [tt2_and] at h2
    unfold andGrid
    generalize ψ (seed.addBlack ((layout2 8).black (input2 a b))).black + k = z at h2 ⊢
    cases hab : (a && b)
    · rw [hab] at h2
      have : z ≠ 1 := fun e => by simp_all
      revert this; revert z; decide
    · rw [hab] at h2
      simpa using h2
  -- Linearity: the four values sum to `ψ ∅ = 0`.
  have hempty : ψ ∅ = 0 := by
    have := hψ ∅ ∅
    rw [symmDiff_self, Finset.bot_eq_empty] at this
    have h2 : ψ ∅ + ψ ∅ = 0 := by
      generalize ψ ∅ = z; revert z; decide
    rw [← this] at h2; exact h2
  have hsum := congrArg ψ andGrid_sum
  rw [hψ, hψ, hψ, hempty] at hsum
  have v00 := val false false
  have v01 := val false true
  have v10 := val true false
  have v11 := val true true
  simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false,
    ite_true] at v00 v01 v10 v11
  -- `ψ` of each grid is `k` or `k + 1`; the four sum to `1`, not `0`.
  have e00 : ψ (andGrid false false) = -k := eq_neg_of_add_eq_zero_left v00
  have e01 : ψ (andGrid false true) = -k := eq_neg_of_add_eq_zero_left v01
  have e10 : ψ (andGrid true false) = -k := eq_neg_of_add_eq_zero_left v10
  have e11 : ψ (andGrid true true) = 1 - k := eq_sub_of_add_eq v11
  rw [e00, e01, e10, e11] at hsum
  have key : ∀ k : ZMod 2, -k + -k + (-k + (1 - k)) ≠ 0 := by decide
  exact key k hsum

end Ant
