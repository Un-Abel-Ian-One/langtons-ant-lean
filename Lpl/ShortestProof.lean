import Lpl.ResolutionChecker

/-!
# The shortest refutation of `F` has 3 steps

`F = (x ∨ y) ∧ (x ∨ ¬y) ∧ (¬x ∨ y) ∧ (¬x ∨ ¬y)`.

* **`three_steps_suffice`**: the refutation "resolve on `y` twice, then on `x`" is accepted.
* **`no_short_refutation`**: no list of fewer than 3 resolution steps is accepted, whatever
  indices and pivots it uses.
* **`shortest_refutation`**: so 3 is the minimum length of a resolution refutation of `F`, and
  every refutation the 21-bit checker accepts (all have 3 steps) is a shortest one.

The step indices range over all natural numbers. A step whose index points past the end of
the clause list makes the whole run invalid (`run_cons_some`), so only indices below 4 (first
step) and 5 (second step) can matter; those finitely many cases are checked by the kernel.

Standard axioms only.
-/

namespace Ant.Res

/-- If a run with a first step succeeds, both indices of that step are in range, and the run
continues from the clause list with the resolvent appended. -/
theorem run_cons_some {cs : List (Clause 2)} {i j : ℕ} {v : Fin 2}
    {rest : List (ℕ × ℕ × Fin 2)} {cs' : List (Clause 2)}
    (h : run cs ((i, j, v) :: rest) = some cs') :
    i < cs.length ∧ j < cs.length ∧ ∃ r, run (cs ++ [r]) rest = some cs' := by
  simp only [run] at h
  split at h
  · rename_i C D hCi hDj
    split_ifs at h
    exact ⟨(List.getElem?_eq_some_iff.1 hCi).1, (List.getElem?_eq_some_iff.1 hDj).1, _, h⟩
  · exact absurd h (by simp)

theorem accepts_run {cs : List (Clause 2)} {steps : List (ℕ × ℕ × Fin 2)}
    (h : accepts cs steps = true) : ∃ cs', run cs steps = some cs' := by
  unfold accepts at h
  split at h
  · exact ⟨_, ‹_›⟩
  · exact absurd h (by simp)

theorem F_length : F.length = 4 := rfl

/-- **Three steps suffice.** -/
theorem three_steps_suffice : accepts F [(0, 1, 1), (2, 3, 1), (4, 5, 0)] = true := by decide

/-- One-step candidates with indices in range are all rejected. -/
theorem one_step_rejected : ∀ i < 4, ∀ j < 4, ∀ v : Fin 2, accepts F [(i, j, v)] = false := by
  decide +kernel

/-- Two-step candidates with indices in range are all rejected. -/
theorem two_steps_rejected : ∀ i < 4, ∀ j < 4, ∀ v : Fin 2, ∀ i' < 5, ∀ j' < 5, ∀ v' : Fin 2,
    accepts F [(i, j, v), (i', j', v')] = false := by
  decide +kernel

/-- **No refutation of `F` has fewer than 3 steps.** -/
theorem no_short_refutation (steps : List (ℕ × ℕ × Fin 2)) (h : steps.length < 3) :
    accepts F steps = false := by
  by_contra hne
  have hacc : accepts F steps = true := by simpa using hne
  match steps, h, hacc with
  | [], _, hacc => exact absurd hacc (by decide)
  | [(i, j, v)], _, hacc =>
    obtain ⟨_, hrun⟩ := accepts_run hacc
    obtain ⟨hi, hj, -⟩ := run_cons_some hrun
    rw [F_length] at hi hj
    rw [one_step_rejected i hi j hj v] at hacc
    exact absurd hacc (by decide)
  | [(i, j, v), (i', j', v')], _, hacc =>
    obtain ⟨_, hrun⟩ := accepts_run hacc
    obtain ⟨hi, hj, r, hrun'⟩ := run_cons_some hrun
    obtain ⟨hi', hj', -⟩ := run_cons_some hrun'
    rw [F_length] at hi hj
    simp only [List.length_append, F_length, List.length_singleton] at hi' hj'
    rw [two_steps_rejected i hi j hj v i' hi' j' hj' v'] at hacc
    exact absurd hacc (by decide)

/-- **The shortest resolution refutation of `F` has exactly 3 steps.** -/
theorem shortest_refutation :
    (∃ steps : List (ℕ × ℕ × Fin 2), steps.length = 3 ∧ accepts F steps = true) ∧
      ∀ steps : List (ℕ × ℕ × Fin 2), accepts F steps = true → 3 ≤ steps.length := by
  refine ⟨⟨_, rfl, three_steps_suffice⟩, fun steps h => ?_⟩
  by_contra hlt
  rw [no_short_refutation steps (by omega)] at h
  exact absurd h (by decide)

/-- **Every proof the 21-bit checker accepts is a shortest refutation**: it decodes to a
refutation of `F` with 3 steps, the minimum. -/
theorem accepted_are_shortest (bits : Fin 21 → Bool) (h : checker bits = true) :
    accepts F (decode (fun i => if h : i < 21 then bits ⟨i, h⟩ else false) 3 3) = true ∧
      (decode (fun i => if h : i < 21 then bits ⟨i, h⟩ else false) 3 3).length = 3 ∧
      ∀ steps : List (ℕ × ℕ × Fin 2), accepts F steps = true → 3 ≤ steps.length :=
  ⟨h, by simp [decode], shortest_refutation.2⟩

end Ant.Res
