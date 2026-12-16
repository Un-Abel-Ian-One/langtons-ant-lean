import Lpl.LocalGadgets
import Lpl.Stair

/-!
# The switch: a branching-program node for the ant

A node of a branching program reads one input bit and continues on one of two edges. For the
ant, the bit is the colour of one cell, the **switch** `cellL` of `Lpl/Checker1.lean`, in front
of a head going south-west:

* **bit 1** (switch black): the left turn; the head leaves south-east (`gL`) after 2,599 steps;
* **bit 0** (switch white): the highway runs on for `K` periods to a second left-turn cell
  `wCell K` (always black), and leaves south-east on a parallel lane (`fwd K * gL`).

Both edges leave as clean heads going the same way, ready for the next gadget.

**`switch_at`**: for every branch length `K ≥ 1`, at every rigid motion `g`, on a known region
holding the switch layout and extra cells `E`, the ant becomes the bit's head (plus `E`), known
on the region minus the switch's debris, provided the switch's zone (`switchTraj`) lies in the
region and avoids `E`. The conditions are about the zone and the debris only, so a route through
many switches is checked as in `Lpl/MergeRoute.lean`.

Nothing here is a new finite fact: the straight road is proved for every length from
`seed_periods` (**`road_at`**, with its debris behind the head, **`road_debris_behind`**), and the
turn uses `modelL_head`, `modelL_reads` and the reach bound `modelL_aC` (`aC ≤ 172` on the turn's
zone, while `aC (wCell K) = 168 + 8 K`).
-/

namespace Ant

/-! ## The straight road, locally -/

/-- `k` periods along the seed's highway. -/
def fwd (k : ℕ) : Motion := ⟨0, k • seedShift⟩

theorem fwd_apply (k : ℕ) (q : Pos) : (fwd k).apply q = q + k • seedShift := by
  simp [fwd, Motion.apply, rotate_zero, add_comm]

theorem fwd_inv_apply (k : ℕ) (q : Pos) : (fwd k)⁻¹.apply q = q - k • seedShift := by
  have := Motion.apply_inv_left (fwd k) (q - k • seedShift)
  rwa [fwd_apply, sub_add_cancel] at this

theorem aC_fwd (k : ℕ) (q : Pos) : aC ((fwd k).apply q) = aC q + 8 * k := by
  rw [fwd_apply, aC_add, aC_nsmul]

theorem fwd_lands (k : ℕ) :
    (run (k * 104) seed).pos = (seed.move (fwd k)).pos ∧
      (run (k * 104) seed).heading = (seed.move (fwd k)).heading := by
  have h := seed_periods k
  refine ⟨?_, ?_⟩
  · rw [h.pos]; change _ = (fwd k).apply seed.pos; rw [fwd_apply]
  · rw [h.heading]; change _ = seed.heading + 0; rw [add_zero]

/-- **The straight road, anywhere**: a head at `g` runs `k` periods and is the head at
`g * fwd k`. -/
theorem road_at (g : Motion) (k : ℕ) {W : Pos → Prop} {E : Finset Pos} {s : State}
    (hs : Known W ((seed.move g).addBlack E) s)
    (hz : ∀ q ∈ zone seed (k * 104), W (g.apply q) ∧ g.apply q ∉ E) :
    Known (fun q => W q ∧ g⁻¹.apply q ∉ debris (seed.move (fwd k)) (run (k * 104) seed))
      ((seed.move (g * fwd k)).addBlack E) (run (k * 104) s) :=
  Known.local_at (M₀ := seed) (g' := fwd k) (T := k * 104) g hs hz (fwd_lands k).1
    (fwd_lands k).2

/-- **A straight road leaves nothing ahead**: its debris lies behind the new head's line. -/
theorem road_debris_behind (k : ℕ) {q : Pos}
    (hq : q ∈ debris (seed.move (fwd k)) (run (k * 104) seed)) : aC q < 8 * k := by
  by_contra hlt
  have hahead : ahead seedShift 0 (q - k • seedShift) := by
    change 0 ≤ aC (q - k • seedShift)
    have e : aC (q - k • seedShift) = aC q - 8 * k := by
      unfold aC; rw [dot_sub]; have := aC_nsmul k; unfold aC at this; rw [this]
    rw [e]; omega
  have e1 := (seed_periods k).agree _ hahead
  rw [sub_add_cancel] at e1
  have e2 := color_move (fwd k) seed (q - k • seedShift)
  rw [fwd_apply, sub_add_cancel] at e2
  have hiff := mem_iff_of_color_eq (e1.trans e2.symm)
  unfold debris at hq
  simp only [Finset.mem_union, Finset.mem_sdiff] at hq
  rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (hiff.2 h1)
  · exact h2 (hiff.1 h1)

/-! ## Two lemmas on known regions -/

/-- A black cell of the model can be dropped from it, and from the region. -/
theorem Known.drop {U : Pos → Prop} {M s : State} {c : Pos} {E : Finset Pos}
    (h : Known U (M.addBlack (insert c E)) s) : Known (fun q => U q ∧ q ≠ c) (M.addBlack E) s := by
  refine ⟨h.pos, h.heading, fun q hq => ?_⟩
  have e := h.agree q hq.1
  rw [add_zero] at e ⊢
  rw [e, color_addBlack, color_addBlack]
  simp only [Finset.mem_insert, hq.2, false_or]

theorem addBlack_addBlack (s : State) (A B : Finset Pos) :
    (s.addBlack A).addBlack B = s.addBlack (A ∪ B) :=
  State.ext' rfl rfl (by simp [State.addBlack, Finset.union_assoc])

/-! ## The switch -/

/-- The white branch's turn cell, `K` periods past the switch. -/
def wCell (K : ℕ) : Pos := (fwd K).apply cellL

theorem aC_wCell (K : ℕ) : aC (wCell K) = 168 + 8 * K := by
  rw [wCell, aC_fwd]; rfl

/-- The switch layout for bit `b`: the switch (black for bit 1) and the white branch's turn. -/
def switchCells (K : ℕ) : Bool → Finset Pos
  | true => {cellL, wCell K}
  | false => {wCell K}

/-- The head each bit leaves as. -/
def switchOut (K : ℕ) : Bool → Motion
  | true => gL
  | false => fwd K * gL

/-- How long each bit takes. -/
def switchTime (K : ℕ) : Bool → ℕ
  | true => 2599
  | false => K * 104 + 2599

/-- The cells each bit's run visits (in the switch's own frame). -/
def switchTraj (K : ℕ) : Bool → List Pos
  | true => traj (seed.addBlack {cellL}) 2599
  | false => traj seed (K * 104) ++ (traj (seed.addBlack {cellL}) 2599).map (fwd K).apply

/-- What each bit leaves behind (in the switch's own frame): the cells off which the new head is
known. Bit 1 also leaves the unused turn cell `wCell K`. -/
def switchClear (K : ℕ) : Bool → Pos → Prop
  | true, p => p ≠ wCell K ∧ p ∉ debris (seed.move gL) (run 2599 (seed.addBlack {cellL}))
  | false, p => p ∉ debris (seed.move (fwd K)) (run (K * 104) seed) ∧
      (fwd K)⁻¹.apply p ∉ debris (seed.move gL) (run 2599 (seed.addBlack {cellL}))

/-- **The switch, anywhere.** A head at `g` going into the switch layout for bit `b` (branch
length `K ≥ 1`), on a known region `W` with extras `E`, becomes the head at `g * switchOut K b`
plus `E` after `switchTime K b` steps, known on `W` minus what the switch leaves behind, provided
the switch's zone lies in `W` and avoids `E`. -/
theorem switch_at (g : Motion) {K : ℕ} (hK : 1 ≤ K) (b : Bool) {W : Pos → Prop}
    {E : Finset Pos} {s : State}
    (hs : Known W (((seed.addBlack (switchCells K b)).move g).addBlack E) s)
    (hz : ∀ q ∈ switchTraj K b, W (g.apply q) ∧ g.apply q ∉ E) :
    Known (fun q => W q ∧ switchClear K b (g⁻¹.apply q))
      ((seed.move (g * switchOut K b)).addBlack E) (run (switchTime K b) s) := by
  -- the turn's zone never reaches the white branch's turn cell
  have hfar : ∀ q ∈ traj (seed.addBlack {cellL}) 2599, q ≠ wCell K := by
    intro q hq he
    have h1 := modelL_aC q (Finset.mem_union_right _ (List.mem_toFinset.2 hq))
    rw [he, aC_wCell] at h1
    omega
  cases b with
  | true =>
    -- the left turn, with the white branch's turn cell as an extra
    have hm : ((seed.addBlack (switchCells K true)).move g).addBlack E =
        ((seed.addBlack {cellL}).move g).addBlack (insert (g.apply (wCell K)) E) := by
      simp only [switchCells, State.addBlack_move, addBlack_addBlack]
      congr 1; ext q; simp; tauto
    rw [hm] at hs
    have h := turnL_at g hs fun q hq => by
      have hq' := List.mem_toFinset.1 hq
      refine ⟨(hz q hq').1, ?_⟩
      rw [Finset.mem_insert, not_or]
      exact ⟨fun he => hfar q hq' (Motion.apply_injective g he), (hz q hq').2⟩
    refine (Known.drop h).mono fun q hq => ⟨⟨hq.1, hq.2.2⟩, fun he => hq.2.1 ?_⟩
    rw [he, Motion.apply_inv_left]
  | false =>
    -- the straight road, with the white branch's turn cell as an extra
    have hm : ((seed.addBlack (switchCells K false)).move g).addBlack E =
        (seed.move g).addBlack (insert (g.apply (wCell K)) E) := by
      simp only [switchCells, State.addBlack_move, addBlack_addBlack, Finset.image_singleton]
      rfl
    rw [hm] at hs
    have hzr : ∀ q ∈ traj seed (K * 104), W (g.apply q) ∧ g.apply q ∉ E :=
      fun q hq => hz q (List.mem_append_left _ hq)
    have h1 := road_at g K hs fun q hq => by
      have hq' := List.mem_toFinset.1 hq
      refine ⟨(hzr q hq').1, ?_⟩
      rw [Finset.mem_insert, not_or]
      refine ⟨fun he => ?_, (hzr q hq').2⟩
      have he' := Motion.apply_injective g he
      obtain ⟨n, hn, rfl⟩ := mem_traj_iff.1 hq'
      obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 104 ∧ n = j * 104 + i :=
        ⟨n / 104, n % 104, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod' n 104).symm⟩
      have hj : j < K := by
        by_contra hj
        have : K * 104 ≤ j * 104 := Nat.mul_le_mul_right _ (by omega)
        omega
      have h2 := congrArg aC he'
      rw [seed_pos, aC_add, aC_nsmul, aC_wCell] at h2
      have h3 := seed_first_period_reach i hi
      unfold aC at h2
      rw [show seedReach = 20 from rfl] at h3
      omega
    -- the left turn at the end of the road
    have hm2 : (seed.move (g * fwd K)).addBlack (insert (g.apply (wCell K)) E) =
        ((seed.addBlack {cellL}).move (g * fwd K)).addBlack E := by
      rw [State.addBlack_move, addBlack_addBlack, Finset.image_singleton, wCell,
        Motion.apply_mul]
      rfl
    rw [hm2] at h1
    have h2 := turnL_at (g * fwd K) h1 fun q hq => by
      have hq' := List.mem_toFinset.1 hq
      have hz' := hz ((fwd K).apply q) (List.mem_append_right _ (List.mem_map_of_mem hq'))
      rw [Motion.apply_mul]
      refine ⟨⟨hz'.1, ?_⟩, hz'.2⟩
      rw [Motion.apply_inv_left]
      intro hd
      have h3 := road_debris_behind K hd
      have h4 := modelL_reads q hq'
      rw [aC_fwd] at h3
      unfold aC at h3
      omega
    rw [← run_add] at h2
    have et : switchTime K false = 2599 + K * 104 := by simp [switchTime]; omega
    rw [et, show switchOut K false = fwd K * gL from rfl, ← mul_assoc]
    refine h2.mono fun q hq => ⟨⟨hq.1, hq.2.1⟩, ?_⟩
    rw [mul_inv_rev, Motion.apply_mul]
    exact hq.2.2

/-! ## Both edges leave as clean heads -/

/-- Where a state is known to look like `A`, it lies off the debris between `A` and it. -/
theorem Known.not_mem_debris {U : Pos → Prop} {A B : State} (h : Known U A B) {q : Pos}
    (hq : U q) : q ∉ debris A B := by
  have e := h.agree q hq
  rw [add_zero] at e
  have hiff := mem_iff_of_color_eq e
  unfold debris
  simp only [Finset.mem_union, Finset.mem_sdiff]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact h2 (hiff.2 h1)
  · exact h2 (hiff.1 h1)

theorem fwd_mul_gL (K : ℕ) : fwd K * gL = ⟨3, K • seedShift + gL.trans⟩ := SW_left _

/-- A straight road's debris lies in the trail's strip, `bC ≤ 14`. -/
theorem road_debris_bC (k : ℕ) {q : Pos}
    (hq : q ∈ debris (seed.move (fwd k)) (run (k * 104) seed)) : bC q ≤ 14 := by
  unfold debris at hq
  simp only [Finset.mem_union, Finset.mem_sdiff] at hq
  have hA : ∀ p ∈ (seed.move (fwd k)).black, bC p ≤ 14 := by
    intro p hp
    simp only [State.move, Finset.mem_image] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    rw [fwd_apply, bC_add, bC_nsmul, add_zero]
    exact (seed_black_bC p₀ hp₀).2
  have hB : ∀ p ∈ (run (k * 104) seed).black, bC p ≤ 14 := by
    intro p hp
    rcases black_subset _ _ p hp with h | h
    · exact (seed_black_bC p h).2
    · obtain ⟨n, -, rfl⟩ := mem_traj_iff.1 h
      exact (seed_road_bC n).2
  rcases hq with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hA q h1
  · exact hB q h1

/-- **Both edges of the switch are clean heads.** From the bare switch layout, for either bit,
the ant becomes the bit's head, clean on its whole half-plane ahead: the debris, and for bit 1
the unused turn cell, all lie behind it. -/
theorem switch_head {K : ℕ} (hK : 1 ≤ K) (b : Bool) :
    IsHead (switchOut K b) (run (switchTime K b) (seed.addBlack (switchCells K b))) := by
  have h0 : Known (fun _ => True) (((seed.addBlack (switchCells K b)).move 1).addBlack ∅)
      (seed.addBlack (switchCells K b)) := by
    rw [State.move_one, State.addBlack_empty]; exact ShiftedCopy.refl _ _
  have h := switch_at 1 hK b h0 fun q _ => ⟨trivial, Finset.notMem_empty _⟩
  rw [one_mul, State.addBlack_empty] at h
  refine h.mono fun q hq => ⟨trivial, ?_⟩
  rw [inv_one, Motion.apply_one]
  cases b with
  | true =>
    refine ⟨fun he => ?_, Known.not_mem_debris modelL_head hq⟩
    subst he
    have := (headHalf_SE _ _).1 (show headHalf ⟨3, gL.trans⟩ (wCell K) from hq)
    rw [bC_gL, wCell, fwd_apply, bC_add, bC_nsmul, add_zero] at this
    exact absurd this (by decide)
  | false =>
    have hq' : headHalf ⟨3, K • seedShift + gL.trans⟩ q := by
      rw [← fwd_mul_gL]; exact hq
    have hb := (headHalf_SE _ _).1 hq'
    rw [bC_add, bC_nsmul, zero_add, bC_gL] at hb
    refine ⟨fun hd => ?_, ?_⟩
    · have := road_debris_bC K hd
      omega
    · have := (headHalf_mul (fwd K) gL ((fwd K)⁻¹.apply q)).1
      rw [Motion.apply_inv] at this
      exact Known.not_mem_debris modelL_head (this hq)

/-- **And it runs away**, anywhere: at any rigid motion `g`, on either edge. -/
theorem switch_highway (g : Motion) {K : ℕ} (hK : 1 ≤ K) (b : Bool) :
    IsHighway (run (switchTime K b) ((seed.addBlack (switchCells K b)).move g)) 0 104 := by
  have := (switch_head hK b).move g
  rw [← run_move] at this
  exact this.highway.1

end Ant
