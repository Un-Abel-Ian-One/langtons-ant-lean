import Lpl.Merge

/-!
# Local gadgets: zones and debris

Stage 1 of the branching-program compiler. Every gadget (a road, a turn, a merge) is a small
**local model**: the moved seed plus the gadget's own cells. Its run gives two finite sets,
defined by computation:

* its **zone**: the cells the model's ant visits;
* its **debris**: the cells where the model's final state differs from a clean head.

**`Known.local`**: if the real state is known on `W` and there looks like the local model plus
far-away extra cells `E`, the zone lies in `W` and avoids `E`, then after the run the real
state is the new head plus `E`, known on `W` minus the debris. So a route through a layout is
correct as soon as finitely many set conditions hold: every later zone lies in the known
region (no foreign cells on the road) and avoids every earlier debris (the route never crosses
its own past).

The debris left by a gadget placed by a motion `g` appears as "`g⁻¹` of the cell is not in the
debris", not as an image of the debris: a statement with no image is cheaper to match.

The gadgets, at any rigid motion `g`:

* **`turnL_at`**, **`turnR_at`**: the left and right turns of `Lpl/Gadgets.lean`;
* **`merge_local`**: the conveyor merge of `Lpl/Merge.lean`, one theorem per road.

The turns need no facts beyond the existing `modelL_head`, `modelR_head`; the merge uses
`merge_lands`.
-/

namespace Ant

/-- The cells where two states differ in colour. Irreducible: a hypothesis `q ∈ debris A B` about
long concrete runs must never be computed by unfolding (that runs the simulation inside the
elaborator); proofs unfold it explicitly. -/
@[irreducible] def debris (A B : State) : Finset Pos := (A.black \ B.black) ∪ (B.black \ A.black)

/-- The cells a state's ant visits in its first `T` steps. -/
def zone (M : State) (T : ℕ) : Finset Pos := (traj M T).toFinset

theorem mem_zone {M : State} {T i : ℕ} (hi : i < T) : (run i M).pos ∈ zone M T :=
  List.mem_toFinset.2 (mem_traj hi)

/-- Two states with the ant at the same place and heading agree off their debris. -/
theorem known_off_debris {A B : State} (hp : B.pos = A.pos) (hh : B.heading = A.heading) :
    Known (fun q => q ∉ debris A B) A B := by
  refine known_of_check hp hh fun q _ hq => ?_
  simp only [debris, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hq
  exact ⟨hq.1, hq.2⟩

theorem State.addBlack_empty (s : State) : s.addBlack ∅ = s :=
  State.ext' rfl rfl (by simp [State.addBlack])

/-- Adding the same cells to both sides keeps agreement. -/
theorem Known.addBlack {U : Pos → Prop} {M s : State} (h : Known U M s) (E : Finset Pos) :
    Known U (M.addBlack E) (s.addBlack E) := by
  refine ⟨h.pos, h.heading, fun q hq => ?_⟩
  have e := h.agree q hq
  rw [add_zero] at e ⊢
  rw [color_addBlack, color_addBlack, e]

/-- **The local gadget lemma.** The real state is known on `W`, where it looks like the local
model `M₀` plus extras `E`; the model's zone lies in `W` and avoids `E`; after `T` steps the
model's ant stands where the new head `M₁`'s does. Then after `T` steps the real state is `M₁`
plus `E`, known on `W` minus the debris. -/
theorem Known.local {W : Pos → Prop} {M₀ M₁ : State} {E : Finset Pos} {s : State} {T : ℕ}
    (hs : Known W (M₀.addBlack E) s) (hz : ∀ q ∈ zone M₀ T, W q ∧ q ∉ E)
    (hp : (run T M₀).pos = M₁.pos) (hh : (run T M₀).heading = M₁.heading) :
    Known (fun q => W q ∧ q ∉ debris M₁ (run T M₀)) (M₁.addBlack E) (run T s) := by
  have hrun : run T (M₀.addBlack E) = (run T M₀).addBlack E :=
    run_addBlack T M₀ E fun i hi => (hz _ (mem_zone hi)).2
  have hfin : Known (fun q => W q ∧ q ∉ debris M₁ (run T M₀)) (M₁.addBlack E)
      (run T (M₀.addBlack E)) := by
    rw [hrun]
    exact ((known_off_debris hp hh).addBlack E).mono fun q hq => hq.2
  refine hs.gadget T (fun i hi => ?_) hfin fun q hq => hq.1
  have : (run i (M₀.addBlack E)).pos = (run i M₀).pos := by
    rw [run_addBlack i M₀ E fun j hj => (hz _ (mem_zone (by omega))).2]; rfl
  rw [this]
  exact (hz _ (mem_zone hi)).1

/-! ## Moving zones and debris -/

theorem zone_move (g : Motion) (M : State) (T : ℕ) :
    zone (M.move g) T = (zone M T).image g.apply := by
  ext q
  simp only [zone, List.mem_toFinset, Finset.mem_image]
  constructor
  · intro hq
    obtain ⟨i, hi, rfl⟩ := mem_traj_iff.1 hq
    exact ⟨_, mem_traj hi, by rw [run_move]; rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_traj_iff.1 hp
    have := mem_traj (s := M.move g) hi
    rwa [run_move] at this

theorem debris_move (g : Motion) (A B : State) :
    debris (A.move g) (B.move g) = (debris A B).image g.apply := by
  have hi := Motion.apply_injective g
  simp only [debris, State.move, Finset.image_union, Finset.image_sdiff _ _ hi]

/-- **A gadget anywhere.** The local gadget lemma for a model `M₀` and a head `g'` moved by `g`:
the zone and the debris move along. -/
theorem Known.local_at (g : Motion) {W : Pos → Prop} {M₀ : State} {g' : Motion}
    {E : Finset Pos} {s : State} {T : ℕ}
    (hs : Known W ((M₀.move g).addBlack E) s)
    (hz : ∀ q ∈ zone M₀ T, W (g.apply q) ∧ g.apply q ∉ E)
    (hp : (run T M₀).pos = (seed.move g').pos) (hh : (run T M₀).heading = (seed.move g').heading) :
    Known (fun q => W q ∧ g⁻¹.apply q ∉ debris (seed.move g') (run T M₀))
      ((seed.move (g * g')).addBlack E) (run T s) := by
  have h := Known.local (M₁ := seed.move (g * g')) (T := T) hs
    (by
      rw [zone_move]
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact hz p hp)
    (by rw [run_move, State.move_mul]; show g.apply _ = g.apply _; rw [hp])
    (by rw [run_move, State.move_mul]; show _ + g.rot = _ + g.rot; rw [hh])
  have e : debris (seed.move (g * g')) (run T (M₀.move g)) =
      (debris (seed.move g') (run T M₀)).image g.apply := by
    rw [run_move, State.move_mul, debris_move]
  rw [e] at h
  refine h.mono fun q hq => ⟨hq.1, fun hm => hq.2 ?_⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
  rwa [Motion.apply_inv_left]

/-! ## The gadgets -/

/-- **The left turn, anywhere**: a head at `g` with the left-turn cell becomes a head at
`g * gL` after 2,599 steps. -/
theorem turnL_at (g : Motion) {W : Pos → Prop} {E : Finset Pos} {s : State}
    (hs : Known W (((seed.addBlack {cellL}).move g).addBlack E) s)
    (hz : ∀ q ∈ zone (seed.addBlack {cellL}) 2599, W (g.apply q) ∧ g.apply q ∉ E) :
    Known (fun q => W q ∧
        g⁻¹.apply q ∉ debris (seed.move gL) (run 2599 (seed.addBlack {cellL})))
      ((seed.move (g * gL)).addBlack E) (run 2599 s) :=
  Known.local_at g hs hz (by rw [modelL_head.pos, add_zero]) modelL_head.heading

/-- **The right turn, anywhere**: a head at `g` with the right-turn cell becomes a head at
`g * gR` after 7,811 steps. -/
theorem turnR_at (g : Motion) {W : Pos → Prop} {E : Finset Pos} {s : State}
    (hs : Known W (((seed.addBlack {cellR}).move g).addBlack E) s)
    (hz : ∀ q ∈ zone (seed.addBlack {cellR}) 7811, W (g.apply q) ∧ g.apply q ∉ E) :
    Known (fun q => W q ∧
        g⁻¹.apply q ∉ debris (seed.move gR) (run 7811 (seed.addBlack {cellR})))
      ((seed.move (g * gR)).addBlack E) (run 7811 s) :=
  Known.local_at g hs hz (by rw [modelR_head.pos, add_zero]) modelR_head.heading

/-- **The merge, anywhere**: road `k` of the conveyor, moved by `g`, becomes the head at
`g * mergeExit`. -/
theorem merge_local (g : Motion) {k T : ℕ} (hr : (k, T) ∈ mergeRoads) {W : Pos → Prop}
    {E : Finset Pos} {s : State}
    (hs : Known W (((mergeModel k).move g).addBlack E) s)
    (hz : ∀ q ∈ zone (mergeModel k) T, W (g.apply q) ∧ g.apply q ∉ E) :
    Known (fun q => W q ∧
        g⁻¹.apply q ∉ debris (seed.move mergeExit) (run T (mergeModel k)))
      ((seed.move (g * mergeExit)).addBlack E) (run T s) :=
  Known.local_at g hs hz (merge_lands _ hr).1 (merge_lands _ hr).2.1

end Ant
