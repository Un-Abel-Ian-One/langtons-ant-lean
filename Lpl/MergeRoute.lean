import Lpl.LocalGadgets

/-!
# A merged route: two roads, one head

The first complete route built from local gadgets (`Lpl/LocalGadgets.lean`). The layout is the
conveyor's trail plus one right-turn cell on the merge's exit road. A highway arrives on road
`0` or on road `16` (lines `x + y = -140` and `x + y = -172`); the trail merges them, the
merged head leaves north-west, and the right turn sends it north-east.

**`merged_route`**: on either road, the ant becomes the **same** head `mergeExit * gR` (heading
north-east from `(-50, 69)`), clean on its whole half-plane ahead: everything the two routes
left behind (their incoming roads, the damaged trail, the turn's debris) lies behind it.
**`merged_route_highway`**: and it runs away on a highway.

The proof is `merge_local` then `turnR_at`, with the zone and debris conditions checked on the
finite sets (`route_facts`, by `native_decide`, as the model-run facts of `merge`). The facts
walk the runs' visit lists (`traj`) rather than their sets of cells (`zone`): building a set
from a list of 7,000 visits compares every pair, which `native_decide`'s interpreter does
slowly. Each road's facts are checked with its numbers in place, so that the debris is a closed
term and is computed once rather than once per cell.
-/

set_option linter.style.native false

namespace Ant

/-- The right-turn cell on the merge's exit road. -/
def routeCell : Pos := mergeExit.apply cellR

/-- The two roads of the route, with their merge times. -/
def routeRoads : List (ℕ × ℕ) := [(0, 7096), (16, 7128)]

theorem routeRoads_sub : ∀ r ∈ routeRoads, r ∈ mergeRoads := by decide

/-- The layout, with a highway arriving on road `k`. -/
def routeStart (k : ℕ) : State := (mergeModel k).addBlack {routeCell}

/-- The finite conditions: the turn cell is off the merge's zone, the turn's zone is off the
merge's debris, and all debris lies behind the final head. -/
theorem route_facts {k T : ℕ} (hr : (k, T) ∈ routeRoads) :
    routeCell ∉ traj (mergeModel k) T ∧
    (∀ q ∈ traj (seed.addBlack {cellR}) 7811,
      mergeExit.apply q ∉ debris (seed.move mergeExit) (run T (mergeModel k))) ∧
    (∀ q ∈ debris (seed.move mergeExit) (run T (mergeModel k)),
      ¬ headHalf (mergeExit * gR) q) ∧
    (∀ q ∈ debris (seed.move gR) (run 7811 (seed.addBlack {cellR})),
      ¬ headHalf (mergeExit * gR) (mergeExit.apply q)) := by
  -- one road at a time: with the road's numbers in place, the debris is a closed term, which
  -- the compiled check computes once instead of once per cell
  simp only [routeRoads, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> native_decide

theorem State.addBlack_empty (s : State) : s.addBlack ∅ = s :=
  State.ext' rfl rfl (by simp [State.addBlack])

/-- **Two roads, one head.** Arriving on either road, after the merge and the right turn the ant
is the same head `mergeExit * gR`, clean on its whole half-plane ahead. -/
theorem merged_route {k T : ℕ} (hr : (k, T) ∈ routeRoads) :
    IsHead (mergeExit * gR) (run (7811 + T) (routeStart k)) := by
  obtain ⟨f1, f2, f3, f4⟩ := route_facts hr
  have hr' := routeRoads_sub _ hr
  -- the start, known everywhere
  have h0 : Known (fun _ => True) (((mergeModel k).move 1).addBlack {routeCell}) (routeStart k) := by
    rw [State.move_one]; exact ShiftedCopy.refl _ _
  -- the merge
  have h1 := merge_local 1 hr' h0 fun q hq => ⟨trivial, by
    rw [Motion.apply_one, Finset.mem_singleton]
    rintro rfl; exact f1 (List.mem_toFinset.1 hq)⟩
  rw [one_mul] at h1
  -- the right turn: rewrite the head with the turn cell as the turn's model
  have hm : (seed.move mergeExit).addBlack {routeCell} =
      ((seed.addBlack {cellR}).move mergeExit).addBlack ∅ := by
    rw [State.addBlack_empty, State.addBlack_move, Finset.image_singleton]; rfl
  rw [hm] at h1
  have h2 := turnR_at mergeExit h1 fun q hq =>
    ⟨⟨trivial, by rw [inv_one, Motion.apply_one]; exact f2 q (List.mem_toFinset.1 hq)⟩,
      Finset.notMem_empty _⟩
  rw [State.addBlack_empty, ← run_add] at h2
  -- everything left behind lies behind the final head
  refine h2.mono fun q hq => ⟨⟨trivial, fun hm => ?_⟩, fun hm => ?_⟩
  · rw [inv_one, Motion.apply_one] at hm
    exact f3 q hm hq
  · apply f4 _ hm
    rwa [Motion.apply_inv]

/-- **And it runs away on a highway**, heading north-east, whichever road it arrived on. -/
theorem merged_route_highway {k T : ℕ} (hr : (k, T) ∈ routeRoads) :
    IsHighway (run (7811 + T) (routeStart k)) 0 104 :=
  (merged_route hr).highway.1

end Ant
