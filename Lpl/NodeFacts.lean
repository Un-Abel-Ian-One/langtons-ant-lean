import Lpl.BoxRoute
import Lpl.Program

/-!
# Fixed facts about a node, in its own frame

Every node of a compiled layout is a translate of the node at frame `1`, so what happens close to a
node is checked once, here, and moved to every node by `zoneList_move`, `routePast_move` and
`DBox.mem_move`. The node is entered on one of the merge roads 0, 16, 32, 52 and left on the
bit-1 or bit-0 exit.

* **`node_zone_entries`**: the cells a node part visits (any entry road, either bit) avoid the
  half-strip behind every entry, where an incoming edge's last road leaves its junk, whatever its
  length;
* **`node_cells_exits`**: the node's cells (with the switch cell) avoid the half-strip ahead of each
  exit, where the outgoing edge's first road and first turn run, whatever their position;
* **`node_junk_exits`**: so does the junk a node part leaves;
* **`node_boxes`**: everything a node part visits or leaves, and the node's cells, lie in one box;
  nodes 500 lanes apart are clear of each other.
-/

set_option linter.style.native false

namespace Ant

/-- The merge roads a node is entered on. -/
def entryRoads : List ℕ := [0, 16, 32, 52]

/-- Behind a head `e`: lanes from 1 on, along -3 to 7, in `e`'s frame. An incoming road's junk,
however long the road, lies there. -/
def Behind (e : Motion) (q : Pos) : Prop :=
  1 ≤ du (e⁻¹.apply q) ∧ -3 ≤ dv (e⁻¹.apply q) ∧ dv (e⁻¹.apply q) ≤ 7

/-- Ahead of a head `e`: lanes up to 0, along -9 to 19, in `e`'s frame. An outgoing road and the
left turn after it, however long the road, run there. -/
def Ahead (e : Motion) (q : Pos) : Prop :=
  du (e⁻¹.apply q) ≤ 0 ∧ -9 ≤ dv (e⁻¹.apply q) ∧ dv (e⁻¹.apply q) ≤ 19

instance (e : Motion) : DecidablePred (Behind e) := fun q => by unfold Behind; infer_instance
instance (e : Motion) : DecidablePred (Ahead e) := fun q => by unfold Ahead; infer_instance

/-- The cells a node part visits, in the node's frame. -/
def nodeZone (k : ℕ) (b : Bool) : List Pos :=
  zoneList (nodeRoute k (Program.mergeTime k) b) (mergeEntry k)

/-- The junk a node part leaves, in the node's frame. -/
def nodeJunk (k : ℕ) (b : Bool) : Past :=
  routePast [] (nodeRoute k (Program.mergeTime k) b) (mergeEntry k)

/-- The node's cells, with the switch cell, in its frame. -/
def nodeAll : Finset Pos := nodeCells 1 ∪ {nodeSwitch 1}

/-- The box of everything near a node, in its frame. -/
def nodeBox : DBox := ⟨-253, 213, -172, 120⟩

theorem node_zone_entries : ∀ k ∈ entryRoads, ∀ b : Bool, ∀ k' ∈ entryRoads,
    ∀ q ∈ nodeZone k b, ¬ Behind (mergeEntry k') q := by
  native_decide

theorem node_cells_exits : ∀ b : Bool, ∀ c ∈ nodeAll, ¬ Ahead (nodeOut 1 b) c := by
  native_decide

theorem node_junk_exits : ∀ k ∈ entryRoads, ∀ b : Bool,
    ∀ d ∈ nodeJunk k b, ∀ x ∈ d.2.1, ¬ Ahead (nodeOut 1 b) (d.1⁻¹.apply x) := by
  native_decide

theorem node_boxes : ∀ k ∈ entryRoads, ∀ b : Bool,
    (∀ q ∈ nodeZone k b, nodeBox.mem q) ∧
      (∀ d ∈ nodeJunk k b, ∀ x ∈ d.2.1, nodeBox.mem (d.1⁻¹.apply x)) ∧
      ∀ c ∈ nodeAll, nodeBox.mem c := by
  native_decide

end Ant
