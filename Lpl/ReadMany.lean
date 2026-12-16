import Lpl.PieceTable

/-!
# A read-many program: a variable read twice, nodes of one level reading different variables

The program for `f(s, a, b) = (if s then b else a) ⊕ s`, with `s = x₀`, `a = x₁`, `b = x₂`:

* level 0: one node reads `s`;
* level 1: node 0 reads `a`, node 1 reads `b` (two variables in one level);
* level 2: both nodes read `s` again, and send the value `v` of level 1 to the sink `v ⊕ s`.

Each node names its variable (`Program.vars`); the compiled layout, its catalogue and its check
are as for any program, and the switch cell of a node is black iff the bit it reads is 1.

**`readMany_reads`**: for every input, the ant ends as the head of the sink for `f`, on that
head's whole road; **`readMany_highway`**: and runs away. One computed check of the components
(`readMany_catalogueP`), independent of the input.
-/

set_option linter.style.native false

namespace Ant

/-- The program: level 1 node `v` holds the selected value, level 2 node `v` reads `s` again. -/
def readMany : Program :=
  { levels := [[(0, 1)], [(0, 1), (0, 1)], [(0, 1), (1, 0)]], sinks := 2,
    vars := [[0], [1, 2], [0, 0]] }

/-- It computes `(if s then b else a) ⊕ s`. -/
theorem readMany_eval (s a b : Bool) :
    readMany.eval [s, a, b] = if ((if s then b else a) ^^ s) then 1 else 0 := by
  cases s <;> cases a <;> cases b <;> rfl

set_option maxHeartbeats 0 in
-- a computed check replaying the distinct pieces' models: beyond the default heartbeats
/-- **The catalogue check**: every component (each node entered on each of its roads, reading
each bit, with the edge it leaves on; each sink on each of its roads), for all inputs. -/
theorem readMany_catalogueP : readMany.catalogueCheckP = true := by
  native_decide

theorem readMany_catalogue : readMany.catalogueCheck = true :=
  Program.catalogueCheck_of_P _ readMany_catalogueP

/-- **The ant computes `(if s then b else a) ⊕ s`**, reading `s` twice: it ends as the head of the
sink for the value, on that head's whole road. -/
theorem readMany_reads (s a b : Bool) :
    Known
      (onRoad (Program.sinkHead (readMany.frame 3 (if ((if s then b else a) ^^ s) then 1 else 0))))
      (seed.move (Program.sinkHead
        (readMany.frame 3 (if ((if s then b else a) ^^ s) then 1 else 0))))
      (run (routeTime (readMany.route [s, a, b])) (readMany.start [s, a, b])) := by
  have h := readMany.reads_all readMany_catalogue [s, a, b]
  rwa [Program.outHead, readMany_eval] at h

/-- **And it runs away on that sink's highway.** -/
theorem readMany_highway (s a b : Bool) :
    IsHighway (run (routeTime (readMany.route [s, a, b])) (readMany.start [s, a, b])) 0 104 :=
  readMany.highway_all readMany_catalogue _

end Ant
