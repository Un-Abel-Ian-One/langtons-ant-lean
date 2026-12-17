import Lpl.PieceTable
import Lpl.Joins

/-!
# In-degree above 4: the ant computes `x₀ ∧ x₁ ∧ x₂` through join nodes

The full binary tree for `x₀ ∧ x₁ ∧ x₂` (`and3`) sends seven edges into the sink "0", more than a
node's four merge roads take. `withJoins` inserts a join level before the sinks: joins 0 and 1
take four and three of those edges, join 2 the edge into the sink "1", and each join sends both
of its bits to its sink, so the sinks have in-degrees 4 and 2 (`and3J`).

* **`and3J_eval`**: `and3J` computes what `and3` computes. Deleting the join level gives `and3`
  back (`dropAll`, `sameAs`: structural checks), and the general theorems `dropAll_eval`,
  `eval_congr` do the rest; no check per input.
* **`and3_reads`**: for every input the ant ends as the head of the sink for `x₀ ∧ x₁ ∧ x₂`, on that
  head's whole road, from one computed check of `and3J`'s 36 components (`and3J_catalogueP`).
-/

set_option linter.style.native false

namespace Ant

/-- `x₀ ∧ x₁ ∧ x₂` as a full binary tree: level 2 node `i` holds `(x₀, x₁)` as `2x₀ + x₁`. -/
def and3 : Program :=
  { levels := [[(0, 1)], [(0, 1), (2, 3)], [(0, 0), (0, 0), (0, 0), (0, 1)]], sinks := 2 }

theorem and3_eval (x₀ x₁ x₂ : Bool) :
    and3.eval [x₀, x₁, x₂] = if (x₀ && x₁ && x₂) then 1 else 0 := by
  cases x₀ <;> cases x₁ <;> cases x₂ <;> rfl

/-- With a join level before the sinks. -/
def and3J : Program := and3.withJoins

theorem and3J_levels : and3J.levels =
    [[(0, 1)], [(0, 1), (2, 3)], [(0, 0), (0, 0), (1, 1), (1, 2)], [(0, 0), (0, 0), (1, 1)]] := by
  decide

/-- **The joins change nothing**: deleting the join level gives `and3` back. -/
theorem and3J_eval (xs : List Bool) : and3J.eval xs = and3.eval xs := by
  have h1 : Program.dropAll and3J [3] = some (and3J.dropLevel 3) := by
    unfold Program.dropAll
    rw [Program.ite_pos' (by decide)]
    rfl
  have h2 : (and3J.dropLevel 3).sameAs and3 = true := by decide
  rw [← Program.dropAll_eval _ _ _ h1 xs]
  exact Program.eval_congr _ _ h2 xs

set_option maxHeartbeats 0 in
-- a computed check replaying the distinct pieces' models: beyond the default heartbeats
/-- **The catalogue check** of `and3J`: 36 components, 12 objects, for all inputs. -/
theorem and3J_catalogueP : and3J.catalogueCheckP = true := by
  native_decide

theorem and3J_catalogue : and3J.catalogueCheck = true :=
  Program.catalogueCheck_of_P _ and3J_catalogueP

/-- **The ant computes `x₀ ∧ x₁ ∧ x₂`** through the join nodes: it ends as the head of the sink for
the value, on that head's whole road. -/
theorem and3_reads (x₀ x₁ x₂ : Bool) :
    Known (onRoad (Program.sinkHead (and3J.frame 4 (if (x₀ && x₁ && x₂) then 1 else 0))))
      (seed.move (Program.sinkHead (and3J.frame 4 (if (x₀ && x₁ && x₂) then 1 else 0))))
      (run (routeTime (and3J.route [x₀, x₁, x₂])) (and3J.start [x₀, x₁, x₂])) := by
  have h := and3J.reads_all and3J_catalogue [x₀, x₁, x₂]
  rwa [Program.outHead, and3J_eval, and3_eval] at h

/-- **And it runs away on that sink's highway.** -/
theorem and3_highway (x₀ x₁ x₂ : Bool) :
    IsHighway (run (routeTime (and3J.route [x₀, x₁, x₂])) (and3J.start [x₀, x₁, x₂])) 0 104 :=
  and3J.highway_all and3J_catalogue _

end Ant
