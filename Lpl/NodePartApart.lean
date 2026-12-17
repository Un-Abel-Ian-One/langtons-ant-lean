import Lpl.NodePartSep

/-!
# Node parts keep clear of other objects and of earlier junk

For node part `(l, i, k, b)` of a compiled program (`nodePart_coords`: it runs in its node's
box, lanes `-253` to `213` and along `-172` to `120` from the node):

* **`nodePart_avoids_nodes`**: it visits no cell of another node or sink (500 lanes apart, or
  at least 346 along);
* **`nodePart_avoids_edges`**: it visits no turn cell of any edge (they lie at least 175 along past
  their level and 272 before the next);
* **`nodePart_clear_nodes`**: it visits no junk of a node part of an earlier level;
* **`nodePart_clear_edges`**: it visits no junk of an edge of an earlier channel. Only the last
  road of an edge into this level comes close (`edge_junk_end`): into another node it is 500 lanes
  away, into this node its junk lies behind one of the entries, where no node part goes
  (`node_zone_entries`).
-/

attribute [local irreducible] Ant.trail

namespace Ant

namespace Program

theorem along_le_of_lt (p : Program) {l l' : ℕ} (h : l < l') : p.along (l + 1) ≤ p.along l' := by
  rcases Nat.lt_or_ge (l + 1) l' with h' | h'
  · have := p.along_mono h'; omega
  · rw [show l' = l + 1 by omega]

/-- **A node part visits no cell of another node or sink.** -/
theorem nodePart_avoids_nodes (p : Program) {l i k : ℕ} (hk : k ∈ entryRoads) (b : Bool)
    {l' i' : ℕ} (hne : (l', i') ≠ (l, i)) {q x : Pos}
    (hq : q ∈ zoneList (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k))
    (hx : x ∈ nodeCells (p.frame l' i') ∨ x = nodeSwitch (p.frame l' i') ∨
      x ∈ sinkCells (p.frame l' i')) : q ≠ x := by
  rintro rfl
  obtain ⟨c, -, -, h1, h2, h3, h4⟩ := (p.nodePart_coords l i hk b).1 q hq
  obtain ⟨g1, g2, g3, g4⟩ := p.node_cell_coords hx
  rcases lt_trichotomy l' l with hl | rfl | hl
  · have := p.along_mono hl; omega
  · have hi : i' ≠ i := fun h => hne (by rw [h])
    rcases Nat.lt_or_gt_of_ne hi with h | h <;> omega
  · have := p.along_mono hl; omega

/-- **A node part visits no turn cell of any edge.** -/
theorem nodePart_avoids_edges (p : Program) {l i k : ℕ} (hk : k ∈ entryRoads) (b : Bool)
    {l' j' : ℕ} (hj' : j' < (p.srcs l').length) {q : Pos}
    (hq : q ∈ zoneList (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k)) :
    q ∉ routeCells (p.edge l' j') (p.srcHead l' j') := by
  intro hc
  obtain ⟨c, -, -, h1, h2, h3, h4⟩ := (p.nodePart_coords l i hk b).1 q hq
  obtain ⟨g1, g2⟩ := (p.edge_along hj').2.2 q hc
  rcases Nat.lt_or_ge l' l with hl | hl
  · have := p.along_le_of_lt hl; omega
  · rcases Nat.lt_or_ge l l' with h | h
    · have := p.along_mono h; omega
    · rw [show l' = l by omega] at g1; omega

/-- **A node part visits no junk of a node part of an earlier level.** -/
theorem nodePart_clear_nodes (p : Program) {l i k : ℕ} (hk : k ∈ entryRoads) (b : Bool)
    {l' i' k' : ℕ} (hk' : k' ∈ entryRoads) (b' : Bool) (hl : l' < l) {q : Pos}
    (hq : q ∈ zoneList (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k))
    {e : Motion × Finset Pos × Box}
    (he : e ∈ routePast [] (nodeRoute k' (mergeTime k') b') (p.frame l' i' * mergeEntry k'))
    {z : Pos} (hz : z ∈ e.2.1) : q ≠ e.1⁻¹.apply z := by
  intro h
  obtain ⟨c, -, -, h1, h2, h3, h4⟩ := (p.nodePart_coords l i hk b).1 q hq
  obtain ⟨g1, g2, g3, g4⟩ := (p.nodePart_coords l' i' hk' b').2 e he z hz
  have := p.along_mono hl
  rw [h] at h3
  omega

/-- **Where an edge's junk ends**: more than 251 before the next level, or within its last road's
strip, behind its target. -/
theorem edge_junk_end (p : Program) {l j : ℕ} (hj : j < (p.srcs l).length) :
    ∀ e ∈ routePast [] (p.edge l j) (p.srcHead l j), ∀ z ∈ e.2.1,
      dv (e.1⁻¹.apply z) ≤ p.along (l + 1) - 252 ∨
        (laneOf (p.tgtHead l j) - 3 ≤ du (e.1⁻¹.apply z) ∧
          du (e.1⁻¹.apply z) ≤ laneOf (p.tgtHead l j) + 7 ∧
          dv (e.1⁻¹.apply z) ≤ alongOf (p.tgtHead l j) - 1) := by
  obtain ⟨T, -, -, -, -, hV, -, hjk, -⟩ := compiled_edge_regions p l j hj
  have hs := (p.srcHead_parts l j).2.2
  have ht := (p.tgtHead_parts l j).2.2
  have hE : 1 ≤ (p.srcs l).length := by omega
  push_cast [Nat.cast_sub hE] at hV
  intro e he z hz'
  obtain ⟨B, hB, hm⟩ := hjk e he z hz'
  simp only [edgeJunkBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [DBox.mem] at hm <;> push_cast [Nat.cast_sub hE] at hm <;> omega

/-- **A node part visits no junk of an edge of an earlier channel.** -/
theorem nodePart_clear_edges (p : Program) {l i k : ℕ} (hk : k ∈ entryRoads) (b : Bool)
    {l' j' : ℕ} (hj' : j' < (p.srcs l').length) (hl : l' < l) {q : Pos}
    (hq : q ∈ zoneList (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k))
    {e : Motion × Finset Pos × Box} (he : e ∈ routePast [] (p.edge l' j') (p.srcHead l' j'))
    {z : Pos} (hz : z ∈ e.2.1) : q ≠ e.1⁻¹.apply z := by
  intro h
  obtain ⟨c, hc, hqc, h1, h2, h3, h4⟩ := (p.nodePart_coords l i hk b).1 q hq
  have hA := (p.edge_along hj').2.1 e he z hz
  rw [← h] at hA
  rcases Nat.lt_or_ge (l' + 1) l with hl2 | hl2
  · have := p.along_mono hl2; omega
  obtain rfl : l = l' + 1 := by omega
  have hend := p.edge_junk_end hj' e he z hz
  rw [← h] at hend
  rcases hend with hend | ⟨e1, e2, e3⟩
  · omega
  have ht := p.tgtHead_parts l' j'
  rw [← tgtOf_eq] at ht
  by_cases hti : p.tgtOf l' j' = i
  · -- into this node: behind one of its entries
    apply node_zone_entries k hk b (p.roadOf l' j') (p.roadOf_mem l' j') c hc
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
  · -- into another node: 500 lanes away
    have hk' := p.roadOf_cases l' j'
    rcases Nat.lt_or_gt_of_ne hti with h' | h' <;> omega

end Program

end Ant
