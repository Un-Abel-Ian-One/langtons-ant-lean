import Lpl.Route

/-!
# Two connected nodes: a branching program of two levels

The first layout in which branching-program nodes are connected. A **node** at frame `g` is a
conveyor trail (`Lpl/Merge.lean`), three right turns and a switch (`Lpl/Switch.lean`):

* a highway arrives heading south-east on one of the trail's roads; the trail merges it and it
  leaves north-west;
* right turns send it north-east (after 20 periods), south-east (after 30) and south-west (after
  10), clear of the node's own trail and incoming roads;
* the switch reads the node's bit: bit 1 turns south-east at once, bit 0 goes on for 8 periods
  and turns south-east on a parallel lane.

Node A is at the origin, entered on road 0. Its two edges run on for 30 periods and arrive at
node B (`nodeB`, a translate of A) on roads 0 and 16: lanes 32 apart on both sides, so both
edges of A enter B without any lane change. B reads its bit and the ant leaves on B's edge.

**`chain_reads`**: for every input `x₀ x₁`, the layout `chainStart x₀ x₁` (A's bit is the colour of
A's switch cell, B's of B's) runs into the fresh head `nodeOut nodeB x₁` on its whole road; the
head depends only on `x₁`. Whichever edge left A, B's merge turned it into the same walk.
**`chain_highway`**: and it runs away on a highway.

The proof is `route_known` for each of the four routes; the route checks and the layout
equalities are computed (`native_decide`), as the gadget facts are.
-/

set_option linter.style.native false

namespace Ant

/-! ## A node -/

/-- The switch's frame in a node at `g`. -/
def nodeSwitchFrame (g : Motion) : Motion :=
  g * mergeExit * gR * fwd 20 * gR * fwd 30 * gR * fwd 10

/-- A node's fixed cells: the trail, the three right-turn cells and the bit-0 turn cell. -/
def nodeCells (g : Motion) : Finset Pos :=
  trail.image g.apply ∪
    {(g * mergeExit).apply cellR, (g * mergeExit * gR * fwd 20).apply cellR,
      (g * mergeExit * gR * fwd 20 * gR * fwd 30).apply cellR,
      (nodeSwitchFrame g).apply (wCell 8)}

/-- A node's switch cell: black for bit 1. -/
def nodeSwitch (g : Motion) : Pos := (nodeSwitchFrame g).apply cellL

/-- The head a node at `g` leaves as on reading bit `b`. -/
def nodeOut (g : Motion) (b : Bool) : Motion := nodeSwitchFrame g * switchOut 8 b

/-- A node's pieces, entered on merge road `k` (taking `T` steps), reading bit `b`. -/
def nodeRoute (k T : ℕ) (b : Bool) : List Piece :=
  [.merge k T, .turnR, .road 20, .turnR, .road 30, .turnR, .road 10] ++
    (if b then [.turnL] else [.road 8, .turnL])

/-! ## Two nodes -/

/-- Node B: where node A's bit-1 edge, run on for 30 periods, is B's road 0. -/
def nodeB : Motion := nodeOut 1 true * fwd 30 * (mergeEntry 0)⁻¹

/-- The layout for input `x₀ x₁`: both nodes, with each switch cell black iff its bit is 1. -/
def chainLayout (x₀ x₁ : Bool) : Finset Pos :=
  nodeCells 1 ∪ nodeCells nodeB ∪ (if x₀ then {nodeSwitch 1} else ∅) ∪
    (if x₁ then {nodeSwitch nodeB} else ∅)

/-- The start: a fresh highway on node A's road 0, and the layout. -/
def chainStart (x₀ x₁ : Bool) : State := (seed.move (mergeEntry 0)).addBlack (chainLayout x₀ x₁)

/-- The route for input `x₀ x₁`: node A, the edge, node B (entered on road 0 or 16). -/
def chainRoute (x₀ x₁ : Bool) : List Piece :=
  nodeRoute 0 7096 x₀ ++ [.road 30] ++
    nodeRoute (if x₀ then 0 else 16) (if x₀ then 7096 else 7128) x₁

/-- The cells the route does not use: the bit-0 turn cell of a node that reads 1. -/
def chainForeign (x₀ x₁ : Bool) : Finset Pos :=
  (if x₀ then {(nodeSwitchFrame 1).apply (wCell 8)} else ∅) ∪
    (if x₁ then {(nodeSwitchFrame nodeB).apply (wCell 8)} else ∅)

/-- How long the route for `x₀ x₁` takes. -/
def chainTime (x₀ x₁ : Bool) : ℕ := routeTime (chainRoute x₀ x₁)

/-! ## The computed facts -/

theorem chain_cells (x₀ x₁ : Bool) :
    routeCells (chainRoute x₀ x₁) (mergeEntry 0) ∪ chainForeign x₀ x₁ = chainLayout x₀ x₁ := by
  cases x₀ <;> cases x₁ <;> native_decide

theorem chain_end (x₀ x₁ : Bool) :
    routeEnd (chainRoute x₀ x₁) (mergeEntry 0) = nodeOut nodeB x₁ := by
  cases x₀ <;> cases x₁ <;> native_decide

theorem chain_ok (x₀ x₁ : Bool) :
    routeOK [] (chainForeign x₀ x₁) (chainRoute x₀ x₁) (mergeEntry 0) = true := by
  cases x₀ <;> cases x₁ <;> native_decide

theorem chain_endOK (x₀ x₁ : Bool) :
    endOK (routePast [] (chainRoute x₀ x₁) (mergeEntry 0)) (chainForeign x₀ x₁)
      (nodeOut nodeB x₁) = true := by
  cases x₀ <;> cases x₁ <;> native_decide

/-! ## The theorems -/

/-- **Two connected nodes read two bits.** For every input, the ant becomes the fresh head
`nodeOut nodeB x₁` on its whole road: the head depends only on node B's bit. -/
theorem chain_reads (x₀ x₁ : Bool) :
    Known (onRoad (nodeOut nodeB x₁)) (seed.move (nodeOut nodeB x₁))
      (run (chainTime x₀ x₁) (chainStart x₀ x₁)) := by
  have hs : Known (clear []) ((seed.move (mergeEntry 0)).addBlack
      (routeCells (chainRoute x₀ x₁) (mergeEntry 0) ∪ chainForeign x₀ x₁)) (chainStart x₀ x₁) := by
    rw [chain_cells]; exact ShiftedCopy.refl _ _
  have h := route_known _ (fun d hd => by cases hd) (chain_ok x₀ x₁) hs
  rw [chain_end] at h
  exact route_strip h (chain_endOK x₀ x₁)

/-- **And it runs away on a highway**, on node B's edge for `x₁`. -/
theorem chain_highway (x₀ x₁ : Bool) :
    IsHighway (run (chainTime x₀ x₁) (chainStart x₀ x₁)) 0 104 := by
  have hs : Known (clear []) ((seed.move (mergeEntry 0)).addBlack
      (routeCells (chainRoute x₀ x₁) (mergeEntry 0) ∪ chainForeign x₀ x₁)) (chainStart x₀ x₁) := by
    rw [chain_cells]; exact ShiftedCopy.refl _ _
  have h := route_known _ (fun d hd => by cases hd) (chain_ok x₀ x₁) hs
  rw [chain_end] at h
  exact route_highway h (chain_endOK x₀ x₁)

/-- The two output heads differ: node B's bit decides the lane. -/
theorem chain_outputs_differ : nodeOut nodeB true ≠ nodeOut nodeB false := by native_decide

end Ant
