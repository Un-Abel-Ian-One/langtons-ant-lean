import Lpl.Program

/-!
# Layered automata are branching programs

A **layered automaton** has states `0, …, W - 1` and a list of steps; at a step, in state `s`, it
reads bit `var s` of the input (which bit may depend on the state) and moves to `next s b`. At the
end it accepts or rejects by its state. This is exactly a layered read-many branching program: one
level per step, one node per state (`Auto.toProgram`), and a last level that sends each state to
the sink 1 (accept) or 0.

**`Auto.eval_toProgram`**: the program computes what the automaton computes, provided every step
keeps the states below `W`.
-/

namespace Ant

/-- A layered automaton: `W` states, its steps (which bit to read, where to go), acceptance. -/
structure Auto where
  W : ℕ
  steps : List ((ℕ → ℕ) × (ℕ → Bool → ℕ))
  acc : ℕ → Bool

namespace Auto

variable (A : Auto)

/-- The state after running the steps from `s` on input `x`. -/
def runFrom (x : ℕ → Bool) : List ((ℕ → ℕ) × (ℕ → Bool → ℕ)) → ℕ → ℕ
  | [], s => s
  | st :: sts, s => runFrom x sts (st.2 s (x (st.1 s)))

/-- **What the automaton computes**: start in state 0, accept by the final state. -/
def accepts (x : ℕ → Bool) : Bool := A.acc (runFrom x A.steps 0)

/-- The branching program: a level per step and a last level to the sinks. -/
def toProgram : Program where
  levels := A.steps.map (fun st => (List.range A.W).map fun s => (st.2 s false, st.2 s true)) ++
    [(List.range A.W).map fun s => if A.acc s then (1, 1) else (0, 0)]
  sinks := 2
  vars := A.steps.map (fun st => (List.range A.W).map st.1) ++ [List.replicate A.W 0]

/-- Every step keeps the states below `W`. -/
def Closed : Prop := ∀ st ∈ A.steps, ∀ s < A.W, ∀ b, st.2 s b < A.W

theorem getD_map_range' {α : Type} (n : ℕ) (f : ℕ → α) (k : ℕ) (d : α) (h : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **The branching program computes what the automaton computes.** -/
theorem eval_toProgram (hc : A.Closed) (h0 : 0 < A.W) (xs : List Bool) :
    A.toProgram.eval xs = if A.accepts (fun n => xs.getD n false) then 1 else 0 := by
  set x : ℕ → Bool := fun n => xs.getD n false
  set P := A.toProgram
  have hlen : P.levels.length = A.steps.length + 1 := by simp [P, toProgram]
  -- the last level
  have hlast : ∀ s < A.W, P.evalFrom xs 1 A.steps.length s = if A.acc s then 1 else 0 := by
    intro s hs
    rw [Program.evalFrom]
    have e : P.levels.getD A.steps.length [] =
        (List.range A.W).map fun s => if A.acc s then (1, 1) else (0, 0) := by
      simp [P, toProgram, List.getD_eq_getElem?_getD]
    simp only [e, getD_map_range' _ _ _ _ hs]
    cases A.acc s <;> cases P.bitAt xs A.steps.length s <;> rfl
  -- the steps
  have hsteps : ∀ k, k ≤ A.steps.length → ∀ s < A.W,
      P.evalFrom xs (A.steps.length - k + 1) k s =
        if A.acc (runFrom x (A.steps.drop k) s) then 1 else 0 := by
    intro k hk
    induction h : A.steps.length - k generalizing k with
    | zero =>
      intro s hs
      have hk' : k = A.steps.length := by omega
      subst hk'
      simp [hlast s hs, runFrom]
    | succ m ih =>
      intro s hs
      have hkl : k < A.steps.length := by omega
      set st := A.steps[k]
      rw [show m + 1 + 1 = (m + 1) + 1 by rfl, Program.evalFrom]
      have elev : P.levels.getD k [] =
          (List.range A.W).map fun s => (st.2 s false, st.2 s true) := by
        simp [P, toProgram, List.getD_eq_getElem?_getD, List.getElem?_append_left, hkl, st]
      have evar : P.varOf k s = st.1 s := by
        simp [Program.varOf, P, toProgram, List.getD_eq_getElem?_getD,
          List.getElem?_append_left, hkl, hs, st]
      have hnext : (if P.bitAt xs k s then ((P.levels.getD k []).getD s (0, 0)).2
          else ((P.levels.getD k []).getD s (0, 0)).1) = st.2 s (x (st.1 s)) := by
        simp only [elev, getD_map_range' _ _ _ _ hs, Program.bitAt, evar, x]
        cases xs.getD (st.1 s) false <;> rfl
      rw [hnext]
      have hlt : st.2 s (x (st.1 s)) < A.W := hc st (List.getElem_mem hkl) s hs _
      rw [ih (k + 1) (by omega) (by omega) _ hlt, List.drop_eq_getElem_cons hkl]
      rfl
  have := hsteps 0 (by omega) 0 h0
  simp only [Nat.sub_zero, List.drop_zero] at this
  simp only [Program.eval, hlen, accepts]
  exact this

/-- The program's size: a level per step and one more, `W` nodes each. -/
theorem toProgram_levels : A.toProgram.levels.length = A.steps.length + 1 := by
  simp [toProgram]

end Auto

end Ant
