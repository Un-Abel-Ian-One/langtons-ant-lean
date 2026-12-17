import Lpl.EdgeRegions
import Lpl.Components

/-!
# The edges of a channel keep clear of each other's turn cells

**`channel_edges_apart`**: in every well-formed compiled program, no edge of a channel visits a
turn cell of another edge of the same channel. Different edges leave on lanes at least 32 apart
(`srcLane_apart`: edge `j` leaves node `j / 2` on bit `j` even) and arrive on lanes at least 32
apart (`tgtLane_apart`: edges into the same node get different merge roads, `roadOf_ne`, since no
node has more than 4 in-edges).

**`channel_apart`** (pure arithmetic): in a channel of `E` edges, all leaving along `V` and
arriving along `V'`, edge `j` (first road `30 j`, track within 3 lanes of `top + 64 j`) visits no
turn cell of another edge `j'`, as long as different edges have source lanes and target lanes at
least 32 apart and the lowest track `top` is 120 lanes above every source and target. The
up columns are 120 along apart, the tracks 64 lanes apart, every down column comes after every up
column, and the lanes in which edges leave and arrive are distinct.
-/

namespace Ant

/-- A box holds the lane-along point `(u, v)`. -/
def DBox.memUV (b : DBox) (w : ℤ × ℤ) : Prop :=
  b.u0 ≤ w.1 ∧ w.1 ≤ b.u1 ∧ b.v0 ≤ w.2 ∧ w.2 ≤ b.v1

theorem DBox.mem_iff_memUV (b : DBox) (p : Pos) : b.mem p ↔ b.memUV (du p, dv p) := Iff.rfl

/-- **The edges of a channel keep clear of each other's turn cells**, as arithmetic. -/
theorem channel_apart {E j j' : ℕ} {V V' top U₁ U₂ U₁' U₂' T T' : ℤ}
    (hj : j < E) (hj' : j' < E) (hne : j ≠ j')
    (hsrc : U₁ + 32 ≤ U₂ ∨ U₂ + 32 ≤ U₁) (htgt : U₁' + 32 ≤ U₂' ∨ U₂' + 32 ≤ U₁')
    (hT₁ : top + 64 * j ≤ T ∧ T ≤ top + 64 * j + 3)
    (hT₂ : top + 64 * j' ≤ T' ∧ T' ≤ top + 64 * j' + 3)
    (htop : U₁ + 120 ≤ top ∧ U₂ + 120 ≤ top ∧ U₁' + 120 ≤ top ∧ U₂' + 120 ≤ top) :
    ∀ B ∈ edgeZoneBoxes U₁ V T U₁' V' (30 * j) (30 * (E - 1) + 10),
      ∀ w ∈ edgeCellsUV U₂ V T' U₂' (30 * j') (30 * (E - 1) + 10), ¬ B.memUV w := by
  have hjj : (j : ℤ) + 1 ≤ j' ∨ (j' : ℤ) + 1 ≤ j := by omega
  have hE : (1 : ℤ) ≤ E := by omega
  simp only [edgeZoneBoxes, edgeCellsUV, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, DBox.memUV]
  push_cast [Nat.cast_sub (show 1 ≤ E by omega)]
  and_intros <;> omega

/-! ## The compiler's channels -/

theorem getD_flatMap_pair {α β : Type} (f g : α → β) (d : β) (a₀ : α) :
    ∀ (L : List α) (j : ℕ), j < 2 * L.length →
      (L.flatMap fun x => [f x, g x]).getD j d =
        if j % 2 = 0 then f (L.getD (j / 2) a₀) else g (L.getD (j / 2) a₀)
  | [], j, hj => by simp at hj
  | x :: L, 0, _ => by simp
  | x :: L, 1, _ => by simp
  | x :: L, j + 2, hj => by
    have ih := getD_flatMap_pair f g d a₀ L j (by simp at hj; omega)
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp), ← List.getD_eq_getElem?_getD]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel]
    rw [ih, show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = j % 2 by omega]
    simp

namespace Program

/-- Edge `j` of a channel leaves node `j / 2`, on bit 1 if `j` is even. -/
theorem srcs_getD (p : Program) {l j : ℕ} (hj : j < (p.srcs l).length) :
    ((p.srcs l).getD j (0, true, 0)).1 = j / 2 ∧
      ((p.srcs l).getD j (0, true, 0)).2.1 = decide (j % 2 = 0) := by
  have hlen := p.srcs_length l
  have h := getD_flatMap_pair (fun (e : (ℕ × ℕ) × ℕ) => (e.2, true, e.1.2))
    (fun e => (e.2, false, e.1.1)) (0, true, 0) ((0, 0), 0) (p.levels.getD l []).zipIdx j
    (by rw [List.length_zipIdx]; omega)
  have hz : ((p.levels.getD l []).zipIdx.getD (j / 2) ((0, 0), 0)).2 = j / 2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_zipIdx]; omega),
      Option.getD_some, List.getElem_zipIdx]
    simp
  change ((p.levels.getD l []).zipIdx.flatMap fun e =>
    [(e.2, true, e.1.2), (e.2, false, e.1.1)]).getD j (0, true, 0) = _ at h
  simp only [srcs]
  rw [show (((p.levels.getD l []).zipIdx).flatMap fun x =>
      match x with | ⟨succ, i⟩ => [(i, true, succ.2), (i, false, succ.1)]) =
      ((p.levels.getD l []).zipIdx.flatMap fun e => [(e.2, true, e.1.2), (e.2, false, e.1.1)]) from
      rfl, h]
  split_ifs with h2
  · exact ⟨hz, by simp [h2]⟩
  · exact ⟨hz, by simp [h2]⟩

/-- The lane edge `j` leaves on. -/
theorem srcLane (p : Program) {l j : ℕ} (hj : j < (p.srcs l).length) :
    laneOf (p.srcHead l j) = 2 * l + 500 * (j / 2 : ℕ) + 20 - 32 * (j % 2 : ℕ) := by
  rw [(p.srcHead_parts l j).2.1, (p.srcs_getD hj).1, (p.srcs_getD hj).2]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · simp [h, exitLane]
  · simp [h, exitLane]
    omega

/-- **Different edges of a channel leave on lanes at least 32 apart.** -/
theorem srcLane_apart (p : Program) {l j j' : ℕ} (hj : j < (p.srcs l).length)
    (hj' : j' < (p.srcs l).length) (hne : j ≠ j') :
    laneOf (p.srcHead l j) + 32 ≤ laneOf (p.srcHead l j') ∨
      laneOf (p.srcHead l j') + 32 ≤ laneOf (p.srcHead l j) := by
  rw [p.srcLane hj, p.srcLane hj']
  have h1 := Nat.mod_two_eq_zero_or_one j
  have h2 := Nat.mod_two_eq_zero_or_one j'
  have hd := Nat.div_add_mod j 2
  have hd' := Nat.div_add_mod j' 2
  generalize j / 2 = a at hd ⊢
  generalize j' / 2 = a' at hd' ⊢
  generalize j % 2 = r at h1 hd ⊢
  generalize j' % 2 = r' at h2 hd' ⊢
  rcases lt_trichotomy a a' with h | h | h <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> push_cast <;> omega

/-- Counting the indices that satisfy a test is counting the elements. -/
theorem filter_range_length {α : Type} (P : α → Bool) (d : α) :
    ∀ L : List α, ((List.range L.length).filter fun j => P (L.getD j d)).length = L.countP P
  | [] => rfl
  | x :: L => by
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.countP_cons]
    have ih := filter_range_length P d L
    simp only [Function.comp_def, List.getD_cons_succ, List.getD_cons_zero]
    simp only [List.getD_eq_getElem?_getD] at ih
    split_ifs with h <;> simpa using ih

/-- The target of edge `j`. -/
theorem tgtOf_eq (p : Program) (l j : ℕ) : p.tgtOf l j = ((p.srcs l).getD j (0, true, 0)).2.2 :=
  rfl

/-- How many edges enter node `t`: the length of `roadsIn`. -/
theorem roadsIn_length (p : Program) (l t : ℕ) :
    (p.roadsIn (l + 1) t).length = (p.srcs l).countP fun e => e.2.2 == t := by
  simp only [roadsIn, List.length_map]
  exact filter_range_length (fun e : ℕ × Bool × ℕ => e.2.2 == t) (0, true, 0) (p.srcs l)

theorem countP_take_lt {α : Type} (P : α → Bool) (L : List α) {j j' : ℕ} (hjj : j < j')
    (hj : j < L.length) (hP : P L[j] = true) :
    (L.take j).countP P + 1 ≤ (L.take j').countP P := by
  have h1 : (L.take (j + 1)).countP P = (L.take j).countP P + 1 := by
    rw [List.take_add_one, List.countP_append, List.getElem?_eq_getElem hj]
    simp [hP]
  have h2 := (List.take_sublist_take_left (l := L) (show j + 1 ≤ j' by omega)).countP_le (p := P)
  omega

theorem countP_take_le {α : Type} (P : α → Bool) (L : List α) {j : ℕ} (hj : j < L.length)
    (hP : P L[j] = true) : (L.take j).countP P + 1 ≤ L.countP P := by
  have h1 : (L.take (j + 1)).countP P = (L.take j).countP P + 1 := by
    rw [List.take_add_one, List.countP_append, List.getElem?_eq_getElem hj]
    simp [hP]
  have h2 := (List.take_sublist (j + 1) L).countP_le (p := P)
  omega

/-- From the well-formedness check: the targets exist and no node has more than 4 in-edges. -/
theorem wf_parts (p : Program) (hwf : p.wellFormed = true) {l j : ℕ}
    (hj : j < (p.srcs l).length) :
    p.tgtOf l j < p.width (l + 1) ∧ (p.roadsIn (l + 1) (p.tgtOf l j)).length ≤ 4 := by
  obtain ⟨hl, hw, -⟩ := lt_of_srcs hj
  have hlen := p.srcs_length l
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hwf
  obtain ⟨⟨-, hw1⟩, hin⟩ := hwf
  have htgt : p.tgtOf l j < p.width (l + 1) := by
    have hi : j / 2 < p.width l := by omega
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have := hw1 l hl (j / 2) hi true (by simp)
      simp only [↓reduceIte, Nat.add_zero] at this
      rw [show 2 * (j / 2) = j by omega] at this
      exact this.2
    · have := hw1 l hl (j / 2) hi false (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [show 2 * (j / 2) + 1 = j by omega] at this
      exact this.2
  exact ⟨htgt, hin l hl _ htgt⟩

theorem tgtOf_getElem (p : Program) {l i : ℕ} (hi : i < (p.srcs l).length) :
    p.tgtOf l i = (p.srcs l)[i].2.2 := by
  rw [tgtOf_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- **Edges into the same node arrive on different merge roads.** -/
theorem roadOf_ne (p : Program) (hwf : p.wellFormed = true) {l j j' : ℕ}
    (hj : j < (p.srcs l).length) (hj' : j' < (p.srcs l).length) (hlt : j < j')
    (ht : p.tgtOf l j = p.tgtOf l j') : p.roadOf l j ≠ p.roadOf l j' := by
  have hdeg := (p.wf_parts hwf hj').2
  rw [roadsIn_length] at hdeg
  have h1 := countP_take_lt (fun e : ℕ × Bool × ℕ => e.2.2 == p.tgtOf l j') (p.srcs l) hlt
    (by omega) (by simp only [← p.tgtOf_getElem (show j < _ by omega), ht, beq_self_eq_true])
  have h2 := countP_take_le (fun e : ℕ × Bool × ℕ => e.2.2 == p.tgtOf l j') (p.srcs l) hj'
    (by simp only [← p.tgtOf_getElem hj', beq_self_eq_true])
  change [0, 16, 32, 52].getD (((p.srcs l).take j).countP fun e => e.2.2 == p.tgtOf l j) 0 ≠
    [0, 16, 32, 52].getD (((p.srcs l).take j').countP fun e => e.2.2 == p.tgtOf l j') 0
  rw [ht]
  generalize ((p.srcs l).take j).countP _ = c at h1 ⊢
  generalize ((p.srcs l).take j').countP _ = c' at h1 h2 ⊢
  obtain rfl | rfl | rfl | rfl : c' = 0 ∨ c' = 1 ∨ c' = 2 ∨ c' = 3 := by omega
  all_goals obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  all_goals first | omega | decide

/-- **Different edges of a channel arrive on lanes at least 32 apart.** -/
theorem tgtLane_apart (p : Program) (hwf : p.wellFormed = true) {l j j' : ℕ}
    (hj : j < (p.srcs l).length) (hj' : j' < (p.srcs l).length) (hne : j ≠ j') :
    laneOf (p.tgtHead l j) + 32 ≤ laneOf (p.tgtHead l j') ∨
      laneOf (p.tgtHead l j') + 32 ≤ laneOf (p.tgtHead l j) := by
  rw [(p.tgtHead_parts l j).2.1, (p.tgtHead_parts l j').2.1, ← tgtOf_eq, ← tgtOf_eq]
  have hk := p.roadOf_cases l j
  have hk' := p.roadOf_cases l j'
  by_cases ht : p.tgtOf l j = p.tgtOf l j'
  · have hr : p.roadOf l j ≠ p.roadOf l j' := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact p.roadOf_ne hwf hj hj' h ht
      · exact (p.roadOf_ne hwf hj' hj h ht.symm).symm
    rw [ht]
    omega
  · rcases Nat.lt_or_gt_of_ne ht with h | h <;> omega

/-- **In every compiled channel, no edge visits another edge's turn cell.** -/
theorem channel_edges_apart (p : Program) (hwf : p.wellFormed = true) {l j j' : ℕ}
    (hj : j < (p.srcs l).length) (hj' : j' < (p.srcs l).length) (hne : j ≠ j') :
    ∀ q ∈ zoneList (p.edge l j) (p.srcHead l j),
      q ∉ routeCells (p.edge l j') (p.srcHead l j') := by
  intro q hq hc
  obtain ⟨T, hT1, hT2, -, -, -, hz, -, -⟩ := compiled_edge_regions p l j hj
  obtain ⟨T', hT1', hT2', -, -, -, -, -, hcells⟩ := compiled_edge_regions p l j' hj'
  obtain ⟨B, hB, hm⟩ := hz q hq
  have hw := hcells q hc
  rw [(p.srcHead_parts l j').2.2, ← (p.srcHead_parts l j).2.2] at hw
  have hs1 := p.top_ge l hj
  have hs2 := p.top_ge l hj'
  exact channel_apart hj hj' hne (p.srcLane_apart hj hj' hne) (p.tgtLane_apart hwf hj hj' hne)
    ⟨hT1, hT2⟩ ⟨hT1', hT2'⟩ ⟨hs1.1, hs2.1, hs1.2, hs2.2⟩ B hB _ hw hm

end Program

end Ant
