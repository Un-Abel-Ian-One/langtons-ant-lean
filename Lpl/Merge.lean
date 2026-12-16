import Lpl.KnownRegion
import Lpl.PathThm

/-!
# A merge gadget: the conveyor

The **trail** is the seed's south-west highway after 6,000 steps, frozen. A fresh highway
heading south-east that hits it at a right angle is carried back along it and leaves heading
north-west. Roads that hit the trail at different points leave on the very same walk, so the
trail **merges** them: whichever road the ant arrives on, it continues as one and the same head.
Only one route of a layout is ever travelled, so the damage a ride does to the trail never
matters. (`tools/merge_gadget.py` finds these roads and times.)

Road `k` is the seed turned to head south-east and placed at `(-150 - k, 10 - k)`, on the line
`x + y = -140 - 2k`; it hits the trail at `(-70 - k, -70 - k)`. The exit runs back across the
entry line, so the gadget is stated on known regions (`Lpl/KnownRegion.lean`): before, the
half-plane ahead of the entry together with the exit's **corridor** `-12 ≤ x + y ≤ 12`; after,
the part of the corridor ahead of the exit head.

* **`merge`**: for each road in `mergeRoads`, a state that looks like that road's model on its
  entry region is, after the road's own number of steps, the **same** head `mergeExit` on the
  corridor ahead.
* **`merge_at`**: the same for the trail and the roads moved by any rigid motion.
* **`merge_highway`**: and from there the ant runs away north-west on a highway.

Trust: the finite facts about the eight model runs (up to 7,860 steps, on a trail of 717 cells)
use `native_decide`, as the gadget facts of `Lpl/Anywhere.lean` do; everything else uses only the
standard axioms.
-/

set_option linter.style.native false

namespace Ant

/-- The trail: the seed's south-west highway after 6,000 steps. -/
def trail : Finset Pos := (run 6000 seed).black

/-- Road `k`: the seed turned to head south-east, at `(-150 - k, 10 - k)`. -/
def mergeEntry (k : ℕ) : Motion := ⟨3, (-150 - (k : ℤ), 10 - (k : ℤ))⟩

/-- The model of road `k`: its fresh highway and the trail. -/
def mergeModel (k : ℕ) : State := (seed.move (mergeEntry k)).addBlack trail

/-- The exit's corridor: `-12 ≤ x + y ≤ 12`. -/
def corridor (q : Pos) : Prop := -12 ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ 12

instance : DecidablePred corridor := fun q => by unfold corridor; infer_instance

/-- The common exit head: heading north-west, at `(-28, 30)`. -/
def mergeExit : Motion := ⟨1, (-28, 30)⟩

/-- The roads, with the number of steps each takes to become the exit head. -/
def mergeRoads : List (ℕ × ℕ) :=
  [(0, 7096), (1, 7098), (2, 7100), (4, 7104), (8, 7112), (16, 7128), (32, 7160), (52, 7860)]

/-- Each model reads only cells ahead of its entry or in the corridor. -/
theorem merge_reads : ∀ r ∈ mergeRoads,
    ∀ q ∈ traj (mergeModel r.1) r.2, headHalf (mergeEntry r.1) q ∨ corridor q := by
  native_decide

/-- Each model, after its number of steps, is the exit head on the corridor ahead. -/
theorem merge_lands : ∀ r ∈ mergeRoads,
    (run r.2 (mergeModel r.1)).pos = (seed.move mergeExit).pos ∧
    (run r.2 (mergeModel r.1)).heading = (seed.move mergeExit).heading ∧
    ∀ q ∈ (seed.move mergeExit).black ∪ (run r.2 (mergeModel r.1)).black,
      headHalf mergeExit q ∧ corridor q →
        (q ∈ (seed.move mergeExit).black ↔ q ∈ (run r.2 (mergeModel r.1)).black) := by
  native_decide

/-- **The merge.** Whichever road the ant arrives on, it becomes the same head `mergeExit` on
the corridor ahead. -/
theorem merge {k T : ℕ} (hr : (k, T) ∈ mergeRoads) {s : State}
    (hs : Known (fun q => headHalf (mergeEntry k) q ∨ corridor q) (mergeModel k) s) :
    Known (fun q => headHalf mergeExit q ∧ corridor q) (seed.move mergeExit) (run T s) := by
  obtain ⟨h1, h2, h3⟩ := merge_lands _ hr
  exact hs.gadget T (fun i hi => merge_reads _ hr _ (mem_traj hi)) (known_of_check h1 h2 h3)
    (fun q hq => Or.inr hq.2)

/-- **The merge, anywhere**: the trail and the roads moved by any rigid motion `h`. -/
theorem merge_at (h : Motion) {k T : ℕ} (hr : (k, T) ∈ mergeRoads) {s : State}
    (hs : Known (fun q => headHalf (mergeEntry k) (h⁻¹.apply q) ∨ corridor (h⁻¹.apply q))
      ((mergeModel k).move h) s) :
    Known (fun q => headHalf mergeExit (h⁻¹.apply q) ∧ corridor (h⁻¹.apply q))
      (seed.move (h * mergeExit)) (run T s) := by
  have h0 : Known (fun q => headHalf (mergeEntry k) q ∨ corridor q) (mergeModel k)
      (s.move h⁻¹) := by
    have hm := hs.move h⁻¹
    rw [← State.move_mul, inv_mul_cancel, State.move_one] at hm
    refine hm.mono fun q hq => ?_
    simpa [inv_inv, Motion.apply_inv_left] using hq
  have h1 := (merge hr h0).move h
  rw [← run_move, State.move_inv, ← State.move_mul] at h1
  exact h1

/-- The seed's road keeps `x - y` between `-3` and `7`. -/
theorem seed_road_width (n : ℕ) :
    -3 ≤ (run n seed).pos.1 - (run n seed).pos.2 ∧ (run n seed).pos.1 - (run n seed).pos.2 ≤ 7 := by
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 104 ∧ n = j * 104 + i :=
    ⟨n / 104, n % 104, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod' n 104).symm⟩
  rw [seed_pos]
  have h : ∀ i < 104, -3 ≤ (run i seed).pos.1 - (run i seed).pos.2 ∧
      (run i seed).pos.1 - (run i seed).pos.2 ≤ 7 := by decide +kernel
  obtain ⟨h1, h2⟩ := h i hi
  simp only [seedShift, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul]
  constructor <;> linarith

/-- **After the merge, the ant runs away north-west on a highway.** -/
theorem merge_highway {k T : ℕ} (hr : (k, T) ∈ mergeRoads) {s : State}
    (hs : Known (fun q => headHalf (mergeEntry k) q ∨ corridor q) (mergeModel k) s) :
    IsHighway (run T s) 0 104 := by
  have h := merge hr hs
  have he : (seed.move mergeExit).addBlack ∅ = seed.move mergeExit := by
    simp [State.addBlack]
  rw [← he] at h
  refine Known.highway h (fun _ => Finset.notMem_empty _) (fun n => ⟨?_, ?_⟩)
  · have := (headHalf_mul mergeExit 1 (run n seed).pos).2 ((headHalf_one _).2 (seed_ahead n))
    rwa [mul_one] at this
  · obtain ⟨h1, h2⟩ := seed_road_width n
    have e : mergeExit.apply (run n seed).pos =
        (-28 + (run n seed).pos.2, 30 - (run n seed).pos.1) := by
      have h10 : (1 : Heading) ≠ 0 := by decide
      have h12 : (1 : Heading) ≠ 2 := by decide
      simp only [Motion.apply, mergeExit, rotate]
      ext
      · simp [cs, sn, h10, h12]
      · simp [cs, sn, h10, h12]; ring
    rw [e]
    unfold corridor
    constructor <;> simp only <;> linarith

end Ant
