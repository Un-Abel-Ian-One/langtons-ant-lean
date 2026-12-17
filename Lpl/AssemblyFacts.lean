import Lpl.SinkSep

/-!
# Two more fixed facts about a node

In the node's frame (computed): a node part entered on road `k` and reading bit `b` ends at the
exit for `b` (`nodePart_end_model`), and its cells are the node's (`nodePart_cells_model`).
-/

set_option linter.style.native false

attribute [local irreducible] Ant.trail

namespace Ant

theorem nodePart_end_model : ∀ k ∈ entryRoads, ∀ b : Bool,
    routeEnd (nodeRoute k (Program.mergeTime k) b) (mergeEntry k) = nodeOut 1 b := by
  native_decide

theorem nodePart_cells_model : ∀ k ∈ entryRoads, ∀ b : Bool,
    routeCells (nodeRoute k (Program.mergeTime k) b) (mergeEntry k) ⊆
      nodeCells 1 ∪ (if b then {nodeSwitch 1} else ∅) := by
  native_decide

end Ant
