import Lpl.Final

/-!
# Langton's ant runs every register program

`Lpl/Final.lean` puts the derivation checker of `Lpl/EncProg.lean` on the ant. Nothing there
depends on what the checker checks: only that it is a register program (`Lpl/RegProg.lean`) whose
commands fit. Here the same, for **any** register program `cs` with registers below `V`:

* `cmdProgram V cs`: its branching program with join trees, a layout for the ant;
* **`cmd_end_pos`**: for every input, the ant ends on the head of sink 1 if the program succeeds
  on the input, and on the head of sink 0 otherwise; the two heads stand on different cells
  (`cmdSinkOut_pos_ne`);
* **`cmd_decides`**: so the ant ends on the head of sink 1 exactly when the program succeeds;
* **`cmd_highway`**: and then it runs away on a highway.

Beyond the standard axioms, these use only the fixed gadget facts of `Lpl/Final.lean`.
-/

namespace Ant

namespace RegProg

variable (V : ℕ) (cs : List Cmd)

theorem toProgram_ok :
    0 < (toProgram V cs).width 0 ∧ ∀ l < (toProgram V cs).levels.length,
      ∀ x ∈ Program.tgts ((toProgram V cs).levels.getD l []), x < (toProgram V cs).width (l + 1) :=
  (toAuto V cs).toProgram_ok (closed_toAuto _) (by simp [toAuto])

/-- The layout that runs the register program `cs`. -/
def cmdProgram : Program := Program.joinTree (toProgram V cs)

/-- The head the ant leaves sink `s` as. -/
def cmdSinkOut (s : ℕ) : Motion :=
  Program.sinkHead ((cmdProgram V cs).frame (cmdProgram V cs).levels.length s)

/-- The ant's state after the run on the layout, with input `xs`. -/
def cmdEnd (xs : List Bool) : State :=
  run (routeTime ((cmdProgram V cs).route xs)) ((cmdProgram V cs).start xs)

/-- Does the program succeed on the input `xs`? -/
def succeeds (xs : List Bool) : Bool := (execAll (fun n => xs.getD n false) cs ⟨0, 0, false⟩).isSome

variable {V cs}

/-- **The ant runs the program**: it ends as the head of sink 1 if the program succeeds, and of
sink 0 otherwise, on that head's whole road. -/
theorem cmd_checks (hV : 0 < V) (hcs : ∀ c ∈ cs, CmdOK V c) (xs : List Bool) :
    let s := if succeeds cs xs then 1 else 0
    Known (onRoad (cmdSinkOut V cs s)) (seed.move (cmdSinkOut V cs s))
      (run (routeTime ((cmdProgram V cs).route xs)) ((cmdProgram V cs).start xs)) := by
  obtain ⟨h0, hr⟩ := toProgram_ok V cs
  have h := Program.reads_joinTree (toProgram V cs) h0 hr xs
  rw [eval_toProgram cs hV hcs xs] at h
  exact h

/-- **And then it runs away on a highway.** -/
theorem cmd_highway (xs : List Bool) : IsHighway (cmdEnd V cs xs) 0 104 := by
  obtain ⟨h0, hr⟩ := toProgram_ok V cs
  exact Program.highway_wf _ (Program.joinTree_wellFormed _ hr h0) xs

/-- **Where the ant ends**: on the head of sink 1 if the program succeeds, and of sink 0
otherwise. -/
theorem cmd_end_pos (hV : 0 < V) (hcs : ∀ c ∈ cs, CmdOK V c) (xs : List Bool) :
    (cmdEnd V cs xs).pos = (cmdSinkOut V cs (if succeeds cs xs then 1 else 0)).trans := by
  have h := (cmd_checks hV hcs xs).pos
  simp only [cmdEnd, add_zero] at h ⊢
  rw [h]
  simp [State.move, Motion.apply, seed, rotate]

/-- The two heads stand on different cells. -/
theorem cmdSinkOut_pos_ne : (cmdSinkOut V cs 0).trans ≠ (cmdSinkOut V cs 1).trans := by
  intro h
  have h0 := (cmdProgram V cs).frame_mul (cmdProgram V cs).levels.length 0 (Program.sinkHead 1)
  have h1 := (cmdProgram V cs).frame_mul (cmdProgram V cs).levels.length 1 (Program.sinkHead 1)
  simp only [cmdSinkOut, Program.sinkHead_frame] at h
  simp only [laneOf] at h0 h1
  rw [h] at h0
  omega

/-- **The ant decides**: it ends on the head of sink 1 exactly when the program succeeds. -/
theorem cmd_decides (hV : 0 < V) (hcs : ∀ c ∈ cs, CmdOK V c) (xs : List Bool) :
    (cmdEnd V cs xs).pos = (cmdSinkOut V cs 1).trans ↔ succeeds cs xs = true := by
  rw [cmd_end_pos hV hcs xs]
  constructor
  · intro h
    by_contra hc
    simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact cmdSinkOut_pos_ne h
  · intro hc
    rw [hc]
    rfl

end RegProg

end Ant
