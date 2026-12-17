import Lpl.NodePartApart

/-!
# Fixed facts about a sink, in its own frame

A sink is entered on one of the merge roads 0, 16, 32, 52 (`sinkRoute k` from `mergeEntry k`) and
sends the ant away south-east from `sinkHead 1`, on its final road. Checked once, here
(`sink_facts`, `sink_cells_road`: computed facts):

* its own route check, its cells, and where it ends;
* the cells it visits avoid the half-strips behind its four entries, where incoming edges leave
  their junk;
* the junk it leaves, for any entry road, and its cells are off its final road;
* everything it visits or leaves lies in one box (`sinkBox`).
-/

set_option linter.style.native false

attribute [local irreducible] Ant.trail

namespace Ant

/-- The cells a sink visits, entered on road `k`, in its frame. -/
def sinkZone (k : ℕ) : List Pos := zoneList (Program.sinkRoute k) (mergeEntry k)

/-- The junk a sink leaves, entered on road `k`, in its frame. -/
def sinkJunk (k : ℕ) : Past := routePast [] (Program.sinkRoute k) (mergeEntry k)

/-- The box of everything near a sink, in its frame. -/
def sinkBox : DBox := ⟨-253, 201, -172, 16⟩

theorem sink_facts : ∀ k ∈ entryRoads,
    routeOK [] (Program.sinkCells 1 \ routeCells (Program.sinkRoute k) (mergeEntry k))
        (Program.sinkRoute k) (mergeEntry k) = true ∧
      routeCells (Program.sinkRoute k) (mergeEntry k) ⊆ Program.sinkCells 1 ∧
      routeEnd (Program.sinkRoute k) (mergeEntry k) = Program.sinkHead 1 ∧
      (∀ k' ∈ entryRoads, ∀ q ∈ sinkZone k, ¬ Behind (mergeEntry k') q) ∧
      (∀ d ∈ sinkJunk k, ∀ x ∈ d.2.1,
        ¬ onRoad (Program.sinkHead 1) (d.1⁻¹.apply x) ∧ sinkBox.mem (d.1⁻¹.apply x)) ∧
      ∀ q ∈ sinkZone k, sinkBox.mem q := by
  native_decide

theorem sink_cells_road : ∀ x ∈ Program.sinkCells 1, ¬ onRoad (Program.sinkHead 1) x := by
  native_decide

theorem sinkHead_one : Program.sinkHead 1 = ⟨3, (29, 131)⟩ := by decide

end Ant
