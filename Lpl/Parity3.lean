import Lpl.PieceTable

/-!
# The ant computes the parity of three bits

The first compiled layout with several nodes per level and crossing edges: the width-2 branching
program for `x₀ ⊕ x₁ ⊕ x₂`. Level 0 has one node; levels 1 and 2 have two (parity so far even or
odd), and the two sinks are "even" (0) and "odd" (1). Between levels 1 and 2 the edges cross:
the even node sends bit 1 to the odd node and the odd node sends bit 1 to the even node.

The compiled layout has 5,083 cells (and a switch cell per node, black iff its level's bit is
1); each route has 55 to 58 pieces and takes 309,010 to 363,962 steps.

**`parity3_reads`**: for every input, the ant ends as the head of the sink for the input's parity,
on that head's whole road; **`parity3_highway`**: and runs away on that sink's highway. Both follow
from one computed check of the layout's components (`parity3_catalogueP`, `native_decide`), which
does not depend on the input (`Lpl/Components.lean`), each distinct piece's model run once and
cells compared only where boxes meet (`Lpl/PieceTable.lean`).
-/

set_option linter.style.native false

namespace Ant

/-- The program: node `i` of a level is "parity so far is `i`". -/
def parity3 : Program := { levels := [[(0, 1)], [(0, 1), (1, 0)], [(0, 1), (1, 0)]], sinks := 2 }

/-- It computes the parity. -/
theorem parity3_eval (x₀ x₁ x₂ : Bool) :
    parity3.eval [x₀, x₁, x₂] = if (x₀ ^^ x₁ ^^ x₂) then 1 else 0 := by
  cases x₀ <;> cases x₁ <;> cases x₂ <;> rfl

set_option maxHeartbeats 0 in
-- a computed check replaying the 26 distinct pieces' models: beyond the default heartbeats
/-- **The catalogue check**, computed with each of the 26 distinct pieces' models run once and
cells compared only where boxes meet (`Lpl/PieceTable.lean`): 18 components (each node entered
on each of its roads, reading each bit, with the edge it leaves on; each sink on each of its
roads) and 7 objects, for all inputs. -/
theorem parity3_catalogueP : parity3.catalogueCheckP = true := by
  native_decide

/-- The catalogue check. -/
theorem parity3_catalogue : parity3.catalogueCheck = true :=
  Program.catalogueCheck_of_P _ parity3_catalogueP

/-- **The ant computes the parity of three bits**: it ends as the head of the sink for
`x₀ ⊕ x₁ ⊕ x₂`, on that head's whole road. -/
theorem parity3_reads (x₀ x₁ x₂ : Bool) :
    Known (onRoad (Program.sinkHead (parity3.frame 3 (if (x₀ ^^ x₁ ^^ x₂) then 1 else 0))))
      (seed.move (Program.sinkHead (parity3.frame 3 (if (x₀ ^^ x₁ ^^ x₂) then 1 else 0))))
      (run (routeTime (parity3.route [x₀, x₁, x₂])) (parity3.start [x₀, x₁, x₂])) := by
  have h := parity3.reads_all parity3_catalogue [x₀, x₁, x₂]
  rwa [Program.outHead, parity3_eval] at h

/-- **And it runs away on that sink's highway.** -/
theorem parity3_highway (x₀ x₁ x₂ : Bool) :
    IsHighway (run (routeTime (parity3.route [x₀, x₁, x₂])) (parity3.start [x₀, x₁, x₂])) 0 104 :=
  parity3.highway_all parity3_catalogue _

/-- The two sinks' heads differ, so the ant's final road tells the parity. -/
theorem parity3_sinks_differ :
    Program.sinkHead (parity3.frame 3 0) ≠ Program.sinkHead (parity3.frame 3 1) := by decide

end Ant
