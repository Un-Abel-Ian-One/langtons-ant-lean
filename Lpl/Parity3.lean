import Lpl.Program

/-!
# The ant computes the parity of three bits

The first compiled layout with several nodes per level and crossing edges: the width-2 branching
program for `x₀ ⊕ x₁ ⊕ x₂`. Level 0 has one node; levels 1 and 2 have two (parity so far even or
odd), and the two sinks are "even" (0) and "odd" (1). Between levels 1 and 2 the edges cross:
the even node sends bit 1 to the odd node and the odd node sends bit 1 to the even node.

The compiled layout has 5,083 cells (and a switch cell per node, black iff its level's bit is
1); each route has 55 to 58 pieces and takes 309,010 to 363,962 steps.

**`parity3_reads`**: for every input, the ant ends as the head of the sink for the input's parity,
on that head's whole road; **`parity3_highway`**: and runs away on that sink's highway. The
checks are computed (`parity3_check`, `native_decide`), one per input.
-/

set_option linter.style.native false

namespace Ant

/-- The program: node `i` of a level is "parity so far is `i`". -/
def parity3 : Program := ⟨[[(0, 1)], [(0, 1), (1, 0)], [(0, 1), (1, 0)]], 2⟩

/-- It computes the parity. -/
theorem parity3_eval (x₀ x₁ x₂ : Bool) :
    parity3.eval [x₀, x₁, x₂] = if (x₀ ^^ x₁ ^^ x₂) then 1 else 0 := by
  cases x₀ <;> cases x₁ <;> cases x₂ <;> rfl

/-! The computed checks, one per input (each replays a route of about 56 pieces). -/

set_option maxHeartbeats 0 in
theorem parity3_check_000 : parity3.check [false, false, false] = true := by
  native_decide

set_option maxHeartbeats 0 in
theorem parity3_check_001 : parity3.check [false, false, true] = true := by
  native_decide

set_option maxHeartbeats 0 in
theorem parity3_check_010 : parity3.check [false, true, false] = true := by
  native_decide

set_option maxHeartbeats 0 in
theorem parity3_check_011 : parity3.check [false, true, true] = true := by
  native_decide

set_option maxHeartbeats 0 in
theorem parity3_check_100 : parity3.check [true, false, false] = true := by
  native_decide

set_option maxHeartbeats 0 in
theorem parity3_check_101 : parity3.check [true, false, true] = true := by
  native_decide

set_option maxHeartbeats 0 in
theorem parity3_check_110 : parity3.check [true, true, false] = true := by
  native_decide

set_option maxHeartbeats 0 in
theorem parity3_check_111 : parity3.check [true, true, true] = true := by
  native_decide

/-- The computed checks for every input. -/
theorem parity3_check (x₀ x₁ x₂ : Bool) : parity3.check [x₀, x₁, x₂] = true := by
  cases x₀ <;> cases x₁ <;> cases x₂
  exacts [parity3_check_000, parity3_check_001, parity3_check_010, parity3_check_011,
    parity3_check_100, parity3_check_101, parity3_check_110, parity3_check_111]

/-- **The ant computes the parity of three bits**: it ends as the head of the sink for
`x₀ ⊕ x₁ ⊕ x₂`, on that head's whole road. -/
theorem parity3_reads (x₀ x₁ x₂ : Bool) :
    Known (onRoad (Program.sinkHead (parity3.frame 3 (if (x₀ ^^ x₁ ^^ x₂) then 1 else 0))))
      (seed.move (Program.sinkHead (parity3.frame 3 (if (x₀ ^^ x₁ ^^ x₂) then 1 else 0))))
      (run (routeTime (parity3.route [x₀, x₁, x₂])) (parity3.start [x₀, x₁, x₂])) := by
  have h := parity3.reads [x₀, x₁, x₂] (parity3_check x₀ x₁ x₂)
  rwa [Program.outHead, parity3_eval] at h

/-- **And it runs away on that sink's highway.** -/
theorem parity3_highway (x₀ x₁ x₂ : Bool) :
    IsHighway (run (routeTime (parity3.route [x₀, x₁, x₂])) (parity3.start [x₀, x₁, x₂])) 0 104 :=
  parity3.highway _ (parity3_check x₀ x₁ x₂)

/-- The two sinks' heads differ, so the ant's final road tells the parity. -/
theorem parity3_sinks_differ :
    Program.sinkHead (parity3.frame 3 0) ≠ Program.sinkHead (parity3.frame 3 1) := by decide

end Ant
