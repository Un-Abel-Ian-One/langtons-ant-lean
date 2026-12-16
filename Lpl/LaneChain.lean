import Lpl.NodeChain
import Lpl.Lanes

/-!
# Two nodes connected by lane-changing edges

The nodes of `Lpl/NodeChain.lean`, but node B (`nodeB2`) is placed 54 lanes higher, so neither
edge of node A runs straight into it. The edges are planned by `edgePlan`: each goes up 20
periods and on, then down 0 periods, and ends on B's road 0 (bit 1) or road 16 (bit 0).

The two edges of a switch run on parallel lanes, 32 apart, and each must keep clear of the
other's turn cells, so the bit-0 edge starts its lane change 60 periods later (its first road)
and ends with a shorter last road: lane changes commute with straight roads, so it still ends
on road 16. (`tools/node_chain.py --lanes` finds such parameters; the only lane changes this
pair of edges cannot make are those that bring the bit-1 edge to within a few lanes of the
bit-0 edge's starting lane.)

**`lanes_reads`**, **`lanes_highway`**: for every input `x₀ x₁`, the ant ends as node B's output
head for `x₁` on its whole road, and runs away. The route checks are computed facts, as in
`Lpl/NodeChain.lean`.
-/

set_option linter.style.native false

namespace Ant

/-- Node B, 54 lanes above where a straight edge would take node A's output. -/
def nodeB2 : Motion := ⟨0, (510, -296)⟩

/-- The edge from node A's output for bit `b` to node B's road for `b` (0 or 16): planned, with
the bit-0 edge staggered by 60 periods. -/
def laneEdge (b : Bool) : List Piece :=
  (edgePlan (if b then 0 else 60) 5 (nodeOut 1 b)
    (nodeB2 * mergeEntry (if b then 0 else 16))).getD []

theorem laneEdge_true : laneEdge true = edgePieces 0 20 5 0 90 := by decide
theorem laneEdge_false : laneEdge false = edgePieces 60 20 5 0 30 := by decide

/-- The layout: both nodes, both edges' turn cells, and the switch cells by the bits. -/
def lanesLayout (x₀ x₁ : Bool) : Finset Pos :=
  nodeCells 1 ∪ nodeCells nodeB2 ∪ routeCells (laneEdge true) (nodeOut 1 true) ∪
    routeCells (laneEdge false) (nodeOut 1 false) ∪ (if x₀ then {nodeSwitch 1} else ∅) ∪
    (if x₁ then {nodeSwitch nodeB2} else ∅)

def lanesStart (x₀ x₁ : Bool) : State := (seed.move (mergeEntry 0)).addBlack (lanesLayout x₀ x₁)

def lanesRoute (x₀ x₁ : Bool) : List Piece :=
  nodeRoute 0 7096 x₀ ++ laneEdge x₀ ++
    nodeRoute (if x₀ then 0 else 16) (if x₀ then 7096 else 7128) x₁

/-- Not on the route: the unused bit-0 turn cells and the other edge's turn cells. -/
def lanesForeign (x₀ x₁ : Bool) : Finset Pos :=
  (if x₀ then {(nodeSwitchFrame 1).apply (wCell 8)} else ∅) ∪
    (if x₁ then {(nodeSwitchFrame nodeB2).apply (wCell 8)} else ∅) ∪
    routeCells (laneEdge !x₀) (nodeOut 1 !x₀)

def lanesTime (x₀ x₁ : Bool) : ℕ := routeTime (lanesRoute x₀ x₁)

theorem lanes_cells (x₀ x₁ : Bool) :
    routeCells (lanesRoute x₀ x₁) (mergeEntry 0) ∪ lanesForeign x₀ x₁ = lanesLayout x₀ x₁ := by
  cases x₀ <;> cases x₁ <;> native_decide

theorem lanes_end (x₀ x₁ : Bool) :
    routeEnd (lanesRoute x₀ x₁) (mergeEntry 0) = nodeOut nodeB2 x₁ := by
  cases x₀ <;> cases x₁ <;> native_decide

theorem lanes_ok (x₀ x₁ : Bool) :
    routeOK [] (lanesForeign x₀ x₁) (lanesRoute x₀ x₁) (mergeEntry 0) = true := by
  cases x₀ <;> cases x₁ <;> native_decide

theorem lanes_endOK (x₀ x₁ : Bool) :
    endOK (routePast [] (lanesRoute x₀ x₁) (mergeEntry 0)) (lanesForeign x₀ x₁)
      (nodeOut nodeB2 x₁) = true := by
  cases x₀ <;> cases x₁ <;> native_decide

theorem lanes_known (x₀ x₁ : Bool) :
    Known (clear (routePast [] (lanesRoute x₀ x₁) (mergeEntry 0)))
      ((seed.move (nodeOut nodeB2 x₁)).addBlack (lanesForeign x₀ x₁))
      (run (lanesTime x₀ x₁) (lanesStart x₀ x₁)) := by
  have hs : Known (clear []) ((seed.move (mergeEntry 0)).addBlack
      (routeCells (lanesRoute x₀ x₁) (mergeEntry 0) ∪ lanesForeign x₀ x₁)) (lanesStart x₀ x₁) := by
    rw [lanes_cells]; exact ShiftedCopy.refl _ _
  have h := route_known _ (fun d hd => by cases hd) (lanes_ok x₀ x₁) hs
  rwa [lanes_end] at h

/-- **Two nodes, lane-changing edges.** For every input, the ant becomes node B's output head for
`x₁` on its whole road. -/
theorem lanes_reads (x₀ x₁ : Bool) :
    Known (onRoad (nodeOut nodeB2 x₁)) (seed.move (nodeOut nodeB2 x₁))
      (run (lanesTime x₀ x₁) (lanesStart x₀ x₁)) :=
  route_strip (lanes_known x₀ x₁) (lanes_endOK x₀ x₁)

/-- **And it runs away on a highway.** -/
theorem lanes_highway (x₀ x₁ : Bool) :
    IsHighway (run (lanesTime x₀ x₁) (lanesStart x₀ x₁)) 0 104 :=
  route_highway (lanes_known x₀ x₁) (lanes_endOK x₀ x₁)

end Ant
