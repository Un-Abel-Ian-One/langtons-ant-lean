import Lpl.Completeness
import Lpl.Symmetry

/-!
# The ant can be run backwards

Langton's ant loses no information. From the state after a step, the previous state can be
recovered exactly:

* the ant came from the cell behind it, `pos - delta heading`;
* that cell's colour was flipped, so its old colour is the current colour plus 1;
* the old heading is the current one minus the turn that old colour causes;
* flipping that cell back restores the grid.

`unstep` does this. `unstep_step` and `step_unstep` say it is an exact inverse, so `step` is a
bijection of states (`stepEquiv`). Hence running the ant for `n` steps is one-to-one
(`run_injective`), and so is "run until a chosen stopping time" (`settled_injective`). For
instance, run each grid until its highway starts: different starting grids always end in
different settled grids. The settled grid is a lossless identity for the starting grid.

Standard axioms only.
-/

namespace Ant

/-- **One step backwards.** -/
def unstep (s : State) : State :=
  { pos := s.pos - delta s.heading
    heading := s.heading - turn (s.color (s.pos - delta s.heading) + 1)
    black := if s.color (s.pos - delta s.heading) + 1 = 0 then
        s.black.erase (s.pos - delta s.heading)
      else insert (s.pos - delta s.heading) s.black }

theorem one_add_one_color : (1 : Color) + 1 = 0 := by decide
theorem zero_add_one_color : (0 : Color) + 1 ≠ 0 := by decide

/-- **`unstep` undoes `step`.** -/
theorem unstep_step (s : State) : unstep (step s) = s := by
  have hpos : (step s).pos - delta (step s).heading = s.pos := by
    rw [step_pos, step_heading, add_sub_cancel_right]
  by_cases hb : s.pos ∈ s.black
  · -- black: the step turned left and erased the cell
    have hc : s.color s.pos = 1 := by simp [State.color, hb]
    have hcol : (step s).color s.pos = 0 := by
      simp [step, State.color, hb, one_ne_zero₂]
    have hbit : bit s = 1 := hc
    apply State.ext'
    · simp only [unstep]; exact hpos
    · simp only [unstep, hpos, hcol, zero_add]
      rw [step_heading, hbit]; abel
    · simp only [unstep, hpos, hcol, zero_add_one_color, ite_false]
      simp [step, hc, one_ne_zero₂, Finset.insert_erase hb]
  · -- white: the step turned right and inserted the cell
    have hc : s.color s.pos = 0 := by simp [State.color, hb]
    have hcol : (step s).color s.pos = 1 := by
      simp [step, State.color, hb]
    have hbit : bit s = 0 := hc
    apply State.ext'
    · simp only [unstep]; exact hpos
    · simp only [unstep, hpos, hcol, one_add_one_color]
      rw [step_heading, hbit]; abel
    · simp only [unstep, hpos, hcol, one_add_one_color, ite_true]
      simp [step, hc, Finset.erase_insert hb]

/-- **`step` undoes `unstep`.** -/
theorem step_unstep (s : State) : step (unstep s) = s := by
  set p := s.pos - delta s.heading with hp
  by_cases hb : p ∈ s.black
  · -- the cell behind is black now, so it was white before
    have hc : s.color p = 1 := by simp [State.color, hb]
    have hu : unstep s = ⟨p, s.heading - turn 0, s.black.erase p⟩ := by
      simp only [unstep, ← hp, hc, one_add_one_color, ite_true]
    have hcol : (unstep s).color (unstep s).pos = 0 := by
      rw [hu]; simp [State.color]
    apply State.ext'
    · rw [step_pos]
      change _ + delta (_ + turn ((unstep s).color (unstep s).pos)) = _
      rw [hcol, hu]; simp only [sub_add_cancel]; rw [hp, sub_add_cancel]
    · rw [step_heading]
      change _ + turn ((unstep s).color (unstep s).pos) = _
      rw [hcol, hu]; simp
    · simp only [step]
      rw [hcol, hu]; simp [Finset.insert_erase hb]
  · -- the cell behind is white now, so it was black before
    have hc : s.color p = 0 := by simp [State.color, hb]
    have hu : unstep s = ⟨p, s.heading - turn 1, insert p s.black⟩ := by
      simp only [unstep, ← hp, hc, zero_add, one_ne_zero₂, ite_false]
    have hcol : (unstep s).color (unstep s).pos = 1 := by
      rw [hu]; simp [State.color]
    apply State.ext'
    · rw [step_pos]
      change _ + delta (_ + turn ((unstep s).color (unstep s).pos)) = _
      rw [hcol, hu]; simp only [sub_add_cancel]; rw [hp, sub_add_cancel]
    · rw [step_heading]
      change _ + turn ((unstep s).color (unstep s).pos) = _
      rw [hcol, hu]; simp
    · simp only [step]
      rw [hcol, hu]; simp [one_ne_zero₂, Finset.erase_insert hb]

/-- **The ant's step is a bijection of states.** -/
def stepEquiv : State ≃ State := ⟨step, unstep, unstep_step, step_unstep⟩

/-- **Running the ant for `n` steps is one-to-one.** -/
theorem run_injective (n : ℕ) : Function.Injective (run n) :=
  Function.Injective.iterate stepEquiv.injective n

/-- **Run backwards**: `n` steps back undo `n` steps forward. -/
theorem unrun_run (n : ℕ) (s : State) : unstep^[n] (run n s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run_succ', Function.iterate_succ_apply, unstep_step]
    exact ih s

/-- **Stopping when you like loses nothing.** For any rule `T` choosing when to stop (for
example, the step where the highway starts), the pair (stopping time, state then) determines
the starting state. -/
theorem settled_injective (T : State → ℕ) :
    Function.Injective fun s => (T s, run (T s) s) := by
  intro s s' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hT, hrun⟩ := h
  rw [hT] at hrun
  exact run_injective _ hrun

end Ant
