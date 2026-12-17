import Lpl.SinkFacts

/-!
# Edge junk and sinks

* **`edge_clear_earlier`**: an edge visits no junk of a node part or edge of an earlier level
  (they lie at least 92 along before it);
* **`edge_clear_own_node`**: nor any junk of the node part it leaves from: near its source it runs
  in the half-strip ahead of the exit, which that junk avoids (`node_junk_exits`);
* a sink (at the level after the last) visits no cell of another object (`sink_avoids_nodes`,
  `sink_avoids_edges`) and no earlier junk (`sink_clear_nodes`, `sink_clear_edges`: the last roads
  into it leave their junk behind its entries);
* **`sink_road_clear`**: on a sink's final road, no junk of any component and no cell of any other
  object: everything else lies before it along, or 500 lanes away.
-/

attribute [local irreducible] Ant.trail

namespace Ant

theorem onRoad_iff (t q : Pos) :
    onRoad ⟨3, t⟩ q ↔ dv t ≤ dv q ∧ du t - 3 ≤ du q ∧ du q ≤ du t + 7 := by
  have h3 : (-3 : Heading) = 1 := by decide
  simp only [onRoad, aC, bC, dot, seedShift, shiftSE, Motion.apply, inv_def, h3, rotate_one, du,
    dv, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  omega

theorem onRoad_mul (g e : Motion) (c : Pos) : onRoad (g * e) (g.apply c) ↔ onRoad e c := by
  simp only [onRoad, mul_inv_rev, Motion.apply_mul, Motion.apply_inv_left]

namespace Program

/-! ## Edge junk -/

/-- **An edge visits no junk of an earlier level.** -/
theorem edge_clear_earlier (p : Program) {l j : ℕ} (hj : j < (p.srcs l).length) {q : Pos}
    (hq : q ∈ zoneList (p.edge l j) (p.srcHead l j)) :
    (∀ {l' i' k' : ℕ}, k' ∈ entryRoads → ∀ b' : Bool, l' < l →
      ∀ e ∈ routePast [] (nodeRoute k' (mergeTime k') b') (p.frame l' i' * mergeEntry k'),
        ∀ z ∈ e.2.1, q ≠ e.1⁻¹.apply z) ∧
    (∀ {l' j' : ℕ}, j' < (p.srcs l').length → l' < l →
      ∀ e ∈ routePast [] (p.edge l' j') (p.srcHead l' j'), ∀ z ∈ e.2.1, q ≠ e.1⁻¹.apply z) := by
  obtain ⟨g1, -, -⟩ := (p.edge_along hj).1 q hq
  refine ⟨fun hk' b' hl e he z hz h => ?_, fun hj' hl e he z hz h => ?_⟩
  · obtain ⟨-, -, -, h4⟩ := (p.nodePart_coords _ _ hk' b').2 e he z hz
    have := p.along_mono hl
    rw [← h] at h4
    omega
  · obtain ⟨-, h2⟩ := (p.edge_along hj').2.1 e he z hz
    have := p.along_le_of_lt hl
    rw [← h] at h2
    omega

/-- **An edge visits no junk of the node part it leaves from.** -/
theorem edge_clear_own_node (p : Program) {l j k : ℕ} (hj : j < (p.srcs l).length)
    (hk : k ∈ entryRoads) {q : Pos} (hq : q ∈ zoneList (p.edge l j) (p.srcHead l j))
    {e : Motion × Finset Pos × Box}
    (he : e ∈ routePast [] (nodeRoute k (mergeTime k) (decide (j % 2 = 0)))
      (p.frame l (j / 2) * mergeEntry k))
    {z : Pos} (hz : z ∈ e.2.1) : q ≠ e.1⁻¹.apply z := by
  intro h
  obtain ⟨g1, -, g3⟩ := (p.edge_along hj).1 q hq
  obtain ⟨-, -, -, h4⟩ := (p.nodePart_coords _ _ hk _).2 e he z hz
  rcases g3 with g3 | g3
  · rw [← h] at h4; omega
  have hs := p.srcHead_parts l j
  have hsrc : p.srcHead l j = p.frame l (j / 2) * nodeOut 1 (decide (j % 2 = 0)) := by
    rw [srcHead, nodeOut_mul, (p.srcs_getD hj).1, (p.srcs_getD hj).2]
  rw [nodePart_junk] at he
  simp only [shiftPast, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  apply node_junk_exits k hk _ d hd z hz
  rw [← ahead_mul (p.frame l (j / 2)), ← hsrc]
  have hz' : (d.1 * (p.frame l (j / 2))⁻¹)⁻¹.apply z =
      (p.frame l (j / 2)).apply (d.1⁻¹.apply z) := by
    simp only [mul_inv_rev, inv_inv, Motion.apply_mul]
  simp only at h
  rw [hz'] at h
  rw [← h]
  generalize p.srcHead l j = G at hs g3 g1 ⊢
  obtain ⟨r, t⟩ := G
  obtain ⟨rfl, -, hs2⟩ := hs
  rw [ahead_iff]
  simp only [laneOf, alongOf, du, dv] at g3 g1 hs2 ⊢
  omega

/-! ## Sinks -/

theorem sink_zone_eq (p : Program) (s i k : ℕ) :
    zoneList (sinkRoute k) (p.frame s i * mergeEntry k) = (sinkZone k).map (p.frame s i).apply :=
  zoneList_move _ _ _

theorem sink_junk_eq (p : Program) (s i k : ℕ) :
    routePast [] (sinkRoute k) (p.frame s i * mergeEntry k) =
      shiftPast (p.frame s i) (sinkJunk k) :=
  routePast_move (p.frame s i) _ [] _

theorem sinkHead_frame (p : Program) (s i : ℕ) :
    sinkHead (p.frame s i) = p.frame s i * sinkHead 1 := by
  simp only [sinkHead, one_mul, mul_assoc]

/-- A cell of the sink's box, placed at sink `i` of level `s`, in lane and along. -/
theorem sinkBox_coords (p : Program) (s i : ℕ) {c : Pos} (hc : sinkBox.mem c) :
    2 * (s : ℤ) + 500 * i - 253 ≤ du ((p.frame s i).apply c) ∧
      du ((p.frame s i).apply c) ≤ 2 * s + 500 * i + 201 ∧
      p.along s - 172 ≤ dv ((p.frame s i).apply c) ∧
      dv ((p.frame s i).apply c) ≤ p.along s + 16 := by
  have hl := p.laneOf_frame s i
  have ha := p.alongOf_frame s i
  have := mem_translate hc (p.frame s i).trans
  rw [show p.frame s i = ⟨0, (p.frame s i).trans⟩ from rfl]
  simp only [laneOf, alongOf] at hl ha
  simp only [DBox.mem, sinkBox, du, dv] at this ⊢
  omega

/-- A sink's final road, in lane and along. -/
theorem sink_road_iff (p : Program) (s i : ℕ) (x : Pos) :
    onRoad (sinkHead (p.frame s i)) x ↔
      p.along s - 102 ≤ dv x ∧ 2 * (s : ℤ) + 500 * i + 157 ≤ du x ∧
        du x ≤ 2 * (s : ℤ) + 500 * i + 167 := by
  have h := p.frame_mul s i (sinkHead 1)
  rw [sinkHead_frame]
  generalize p.frame s i * sinkHead 1 = G at h ⊢
  obtain ⟨r, t⟩ := G
  rw [sinkHead_one] at h
  obtain ⟨rfl, h2, h3⟩ := h
  rw [onRoad_iff]
  simp only [laneOf, alongOf, du, dv] at h2 h3 ⊢
  omega

/-- **Where a sink runs**: what it visits and leaves lies in its box. -/
theorem sink_coords (p : Program) (s i : ℕ) {k : ℕ} (hk : k ∈ entryRoads) :
    (∀ q ∈ zoneList (sinkRoute k) (p.frame s i * mergeEntry k),
      ∃ c ∈ sinkZone k, q = (p.frame s i).apply c ∧
        2 * (s : ℤ) + 500 * i - 253 ≤ du q ∧ du q ≤ 2 * s + 500 * i + 201 ∧
        p.along s - 172 ≤ dv q ∧ dv q ≤ p.along s + 16) ∧
    ∀ e ∈ routePast [] (sinkRoute k) (p.frame s i * mergeEntry k), ∀ z ∈ e.2.1,
      2 * (s : ℤ) + 500 * i - 253 ≤ du (e.1⁻¹.apply z) ∧
        du (e.1⁻¹.apply z) ≤ 2 * s + 500 * i + 201 ∧
        p.along s - 172 ≤ dv (e.1⁻¹.apply z) ∧ dv (e.1⁻¹.apply z) ≤ p.along s + 16 := by
  obtain ⟨-, -, -, -, hj, hz⟩ := sink_facts k hk
  refine ⟨fun q hq => ?_, fun e he z hz' => ?_⟩
  · rw [sink_zone_eq, List.mem_map] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    exact ⟨c, hc, rfl, p.sinkBox_coords s i (hz c hc)⟩
  · rw [sink_junk_eq] at he
    simp only [shiftPast, List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    have := p.sinkBox_coords s i (hj d hd z hz').2
    simpa only [mul_inv_rev, inv_inv, Motion.apply_mul] using this

/-- **A sink visits no cell of another node or sink.** -/
theorem sink_avoids_nodes (p : Program) {s i k : ℕ} (hk : k ∈ entryRoads)
    {l' i' : ℕ} (hne : (l', i') ≠ (s, i)) {q x : Pos}
    (hq : q ∈ zoneList (sinkRoute k) (p.frame s i * mergeEntry k))
    (hx : x ∈ nodeCells (p.frame l' i') ∨ x = nodeSwitch (p.frame l' i') ∨
      x ∈ sinkCells (p.frame l' i')) : q ≠ x := by
  rintro rfl
  obtain ⟨c, -, -, h1, h2, h3, h4⟩ := (p.sink_coords s i hk).1 q hq
  obtain ⟨g1, g2, g3, g4⟩ := p.node_cell_coords hx
  rcases lt_trichotomy l' s with hl | rfl | hl
  · have := p.along_mono hl; omega
  · have hi : i' ≠ i := fun h => hne (by rw [h])
    rcases Nat.lt_or_gt_of_ne hi with h | h <;> omega
  · have := p.along_mono hl; omega

/-- **A sink visits no turn cell of any edge.** -/
theorem sink_avoids_edges (p : Program) {i k : ℕ} (hk : k ∈ entryRoads)
    {l' j' : ℕ} (hj' : j' < (p.srcs l').length) {q : Pos}
    (hq : q ∈ zoneList (sinkRoute k) (p.frame p.levels.length i * mergeEntry k)) :
    q ∉ routeCells (p.edge l' j') (p.srcHead l' j') := by
  intro hc
  obtain ⟨c, -, -, h1, h2, h3, h4⟩ := (p.sink_coords _ i hk).1 q hq
  obtain ⟨-, g2⟩ := (p.edge_along hj').2.2 q hc
  have := p.along_le_of_lt (lt_of_srcs hj').1
  omega

/-- **A sink visits no junk of a node part.** -/
theorem sink_clear_nodes (p : Program) {i k : ℕ} (hk : k ∈ entryRoads)
    {l' i' k' : ℕ} (hk' : k' ∈ entryRoads) (b' : Bool) (hl : l' < p.levels.length) {q : Pos}
    (hq : q ∈ zoneList (sinkRoute k) (p.frame p.levels.length i * mergeEntry k))
    {e : Motion × Finset Pos × Box}
    (he : e ∈ routePast [] (nodeRoute k' (mergeTime k') b') (p.frame l' i' * mergeEntry k'))
    {z : Pos} (hz : z ∈ e.2.1) : q ≠ e.1⁻¹.apply z := by
  intro h
  obtain ⟨c, -, -, h1, h2, h3, h4⟩ := (p.sink_coords _ i hk).1 q hq
  obtain ⟨g1, g2, g3, g4⟩ := (p.nodePart_coords l' i' hk' b').2 e he z hz
  have := p.along_mono hl
  rw [h] at h3
  omega

/-- **A sink visits no junk of an edge.** -/
theorem sink_clear_edges (p : Program) {i k : ℕ} (hk : k ∈ entryRoads)
    {l' j' : ℕ} (hj' : j' < (p.srcs l').length) {q : Pos}
    (hq : q ∈ zoneList (sinkRoute k) (p.frame p.levels.length i * mergeEntry k))
    {e : Motion × Finset Pos × Box} (he : e ∈ routePast [] (p.edge l' j') (p.srcHead l' j'))
    {z : Pos} (hz : z ∈ e.2.1) : q ≠ e.1⁻¹.apply z := by
  intro h
  obtain ⟨c, hc, hqc, h1, h2, h3, h4⟩ := (p.sink_coords _ i hk).1 q hq
  have hl := (lt_of_srcs hj').1
  have hA := (p.edge_along hj').2.1 e he z hz
  rw [← h] at hA
  rcases Nat.lt_or_ge (l' + 1) p.levels.length with hl2 | hl2
  · have := p.along_mono hl2; omega
  have hL : p.levels.length = l' + 1 := by omega
  rw [hL] at hq hqc h1 h2 h3 h4
  have hend := p.edge_junk_end hj' e he z hz
  rw [← h] at hend
  rcases hend with hend | ⟨e1, e2, e3⟩
  · omega
  have ht := p.tgtHead_parts l' j'
  rw [← tgtOf_eq] at ht
  by_cases hti : p.tgtOf l' j' = i
  · -- into this sink: behind one of its entries
    apply (sink_facts k hk).2.2.2.1 (p.roadOf l' j') (p.roadOf_mem l' j') c hc
    rw [← behind_mul (p.frame (l' + 1) i), ← hqc]
    have htgt : p.tgtHead l' j' = p.frame (l' + 1) i * mergeEntry (p.roadOf l' j') := by
      rw [tgtHead, ← tgtOf_eq, hti]
    rw [← htgt]
    generalize p.tgtHead l' j' = G at ht e1 e2 e3 ⊢
    obtain ⟨r, t⟩ := G
    obtain ⟨rfl, -, -⟩ := ht
    rw [behind_iff]
    simp only [laneOf, alongOf, du, dv] at e1 e2 e3 ⊢
    omega
  · -- into another sink: 500 lanes away
    have hk' := p.roadOf_cases l' j'
    rcases Nat.lt_or_gt_of_ne hti with h' | h' <;> omega

/-- **On a sink's final road: no junk of any node part, edge or sink, and no cell of another
object nor of the sink itself.** -/
theorem sink_road_clear (p : Program) (i : ℕ) :
    (∀ {l' i' k' : ℕ}, k' ∈ entryRoads → ∀ b' : Bool, l' < p.levels.length →
      ∀ e ∈ routePast [] (nodeRoute k' (mergeTime k') b') (p.frame l' i' * mergeEntry k'),
        ∀ z ∈ e.2.1, ¬ onRoad (sinkHead (p.frame p.levels.length i)) (e.1⁻¹.apply z)) ∧
    (∀ {l' j' : ℕ}, j' < (p.srcs l').length →
      ∀ e ∈ routePast [] (p.edge l' j') (p.srcHead l' j'), ∀ z ∈ e.2.1,
        ¬ onRoad (sinkHead (p.frame p.levels.length i)) (e.1⁻¹.apply z)) ∧
    (∀ {i' k' : ℕ}, k' ∈ entryRoads →
      ∀ e ∈ routePast [] (sinkRoute k') (p.frame p.levels.length i' * mergeEntry k'),
        ∀ z ∈ e.2.1, ¬ onRoad (sinkHead (p.frame p.levels.length i)) (e.1⁻¹.apply z)) ∧
    (∀ {l' i' : ℕ}, l' ≤ p.levels.length → (l', i') ≠ (p.levels.length, i) → ∀ x : Pos,
      (x ∈ nodeCells (p.frame l' i') ∨ x = nodeSwitch (p.frame l' i') ∨
        x ∈ sinkCells (p.frame l' i')) → ¬ onRoad (sinkHead (p.frame p.levels.length i)) x) ∧
    (∀ {l' j' : ℕ}, j' < (p.srcs l').length → ∀ x ∈ routeCells (p.edge l' j') (p.srcHead l' j'),
      ¬ onRoad (sinkHead (p.frame p.levels.length i)) x) ∧
    ∀ x ∈ sinkCells (p.frame p.levels.length i),
      ¬ onRoad (sinkHead (p.frame p.levels.length i)) x := by
  refine ⟨fun hk' b' hl e he z hz => ?_, fun hj' e he z hz => ?_, fun hk' e he z hz => ?_,
    fun hl hne x hx => ?_, fun hj' x hx => ?_, fun x hx => ?_⟩
  · rw [sink_road_iff]
    obtain ⟨-, -, -, g4⟩ := (p.nodePart_coords _ _ hk' b').2 e he z hz
    have := p.along_mono hl
    omega
  · rw [sink_road_iff]
    obtain ⟨-, g2⟩ := (p.edge_along hj').2.1 e he z hz
    have := p.along_le_of_lt (lt_of_srcs hj').1
    omega
  · rename_i i' k'
    by_cases hi : i' = i
    · subst hi
      rw [sink_junk_eq] at he
      simp only [shiftPast, List.mem_map] at he
      obtain ⟨d, hd, rfl⟩ := he
      have := ((sink_facts k' hk').2.2.2.2.1 d hd z hz).1
      rw [← onRoad_mul (p.frame p.levels.length i'), ← sinkHead_frame] at this
      simpa only [mul_inv_rev, inv_inv, Motion.apply_mul] using this
    · rw [sink_road_iff]
      obtain ⟨g1, g2, -, -⟩ := (p.sink_coords _ i' hk').2 e he z hz
      rcases Nat.lt_or_gt_of_ne hi with h | h <;> omega
  · rename_i l' i'
    rw [sink_road_iff]
    obtain ⟨g1, g2, g3, g4⟩ := p.node_cell_coords hx
    rcases Nat.lt_or_ge l' p.levels.length with hl' | hl'
    · have := p.along_mono hl'; omega
    · obtain rfl : l' = p.levels.length := by omega
      have hi : i' ≠ i := fun h => hne (by rw [h])
      rcases Nat.lt_or_gt_of_ne hi with h | h <;> omega
  · rw [sink_road_iff]
    obtain ⟨-, g2⟩ := (p.edge_along hj').2.2 x hx
    have := p.along_le_of_lt (lt_of_srcs hj').1
    omega
  · rw [sinkCells_eq, Finset.mem_image] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    rw [sinkHead_frame, onRoad_mul]
    exact sink_cells_road c hc

end Program

end Ant
