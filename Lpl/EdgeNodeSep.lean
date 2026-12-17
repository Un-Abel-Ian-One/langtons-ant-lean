import Lpl.ChannelSep

/-!
# Edges keep clear of the nodes

**`edge_avoids_nodes`**: in every compiled program, edge `j` of channel `l` visits no cell of any
node or sink other than its source node; **`edge_own_node`**: nor of its source node; and
**`edge_avoids_edges`**: nor any turn cell of an edge of another channel.

* the cells of a node or sink lie within 140 behind and 100 ahead of its level's place along, and
  238 lanes below to 181 above its own (`nodeCellsBox`, `sinkCellsBox`: computed facts);
* consecutive levels are at least 346 apart along (`along_step`);
* an edge visits cells from its source's along (`A_l + 92`) to 154 before the next level's
  (`edge_along`), and below `A_l + 122` only in the half-strip ahead of its source exit
  (`Ahead`), which its own node's cells avoid (`node_cells_exits`) and other nodes of the level,
  500 lanes away, cannot reach.
-/

set_option linter.style.native false
-- the node's trail is a computed set: elaborating proofs about it must not unfold it (it would run
-- the ant for 6000 steps)
attribute [local irreducible] Ant.trail

namespace Ant

/-- The box of a node's cells, in its frame. -/
def nodeCellsBox : DBox := ⟨-238, 181, -140, 100⟩

/-- The box of a sink's cells, in its frame. -/
def sinkCellsBox : DBox := ⟨-238, 181, -140, 7⟩

theorem nodeAll_box : ∀ c ∈ nodeAll, nodeCellsBox.mem c := by native_decide

theorem sinkCells_box : ∀ c ∈ Program.sinkCells 1, sinkCellsBox.mem c := by native_decide

/-! ## Moving a node -/

theorem comp_apply_one (g : Motion) : g.apply ∘ Motion.apply 1 = g.apply :=
  funext fun q => by simp [Motion.apply_one]

theorem nodeCells_eq (g : Motion) : nodeCells g = (nodeCells 1).image g.apply := by
  simp only [nodeCells, nodeSwitchFrame, one_mul, Finset.image_union, Finset.image_insert,
    Finset.image_singleton, Finset.image_image, Motion.apply_mul, mul_assoc, comp_apply_one]

theorem nodeSwitch_eq (g : Motion) : nodeSwitch g = g.apply (nodeSwitch 1) := by
  simp only [nodeSwitch, nodeSwitchFrame, one_mul, Motion.apply_mul, mul_assoc]

theorem sinkCells_eq (g : Motion) : Program.sinkCells g = (Program.sinkCells 1).image g.apply := by
  simp only [Program.sinkCells, one_mul, Finset.image_union, Finset.image_insert,
    Finset.image_singleton, Finset.image_image, Motion.apply_mul, mul_assoc, comp_apply_one]

theorem mem_nodeAll_cells {c : Pos} (h : c ∈ nodeCells 1) : c ∈ nodeAll := by
  simp [nodeAll, h]

theorem mem_nodeAll_switch : nodeSwitch 1 ∈ nodeAll := by
  simp [nodeAll]

/-- In global lane and along: a box moved by a translation. -/
theorem mem_translate {b : DBox} {c : Pos} (h : b.mem c) (t : Pos) :
    (⟨b.u0 + du t, b.u1 + du t, b.v0 + dv t, b.v1 + dv t⟩ : DBox).mem
      ((⟨0, t⟩ : Motion).apply c) := by
  have := DBox.mem_move h ⟨0, t⟩
  simpa [DBox.move, DBox.rot] using this

/-! ## Levels along -/

namespace Program

/-- **Consecutive levels are at least 346 apart along.** -/
theorem along_step (p : Program) (l : ℕ) : p.along l + 346 ≤ p.along (l + 1) := by
  simp only [along, nextAlong]
  omega

theorem along_mono (p : Program) {l l' : ℕ} (h : l < l') : p.along l + 346 ≤ p.along l' := by
  induction l' with
  | zero => omega
  | succ l' ih =>
    have := p.along_step l'
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · have := ih h
      omega
    · exact this

/-- **Where an edge runs along**: it visits cells from its source's along `A_l + 92` to 154 before
the next level's, and below `A_l + 122` only within 9 lanes below and 19 above its source lane; its
junk lies between `A_l + 92` and 161 before the next level; its turn cells between `A_l + 175` and
272 before the next level. -/
theorem edge_along (p : Program) {l j : ℕ} (hj : j < (p.srcs l).length) :
    (∀ q ∈ zoneList (p.edge l j) (p.srcHead l j),
      p.along l + 92 ≤ dv q ∧ dv q ≤ p.along (l + 1) - 154 ∧
        (p.along l + 122 ≤ dv q ∨
          (laneOf (p.srcHead l j) - 9 ≤ du q ∧ du q ≤ laneOf (p.srcHead l j) + 19))) ∧
    (∀ e ∈ routePast [] (p.edge l j) (p.srcHead l j), ∀ z ∈ e.2.1,
      p.along l + 92 ≤ dv (e.1⁻¹.apply z) ∧ dv (e.1⁻¹.apply z) ≤ p.along (l + 1) - 161) ∧
    ∀ c ∈ routeCells (p.edge l j) (p.srcHead l j),
      p.along l + 175 ≤ dv c ∧ dv c ≤ p.along (l + 1) - 272 := by
  obtain ⟨T, -, -, -, -, hV, hz, hjk, hc⟩ := compiled_edge_regions p l j hj
  have hs := (p.srcHead_parts l j).2.2
  have ht := (p.tgtHead_parts l j).2.2
  have hE : 1 ≤ (p.srcs l).length := by omega
  push_cast [Nat.cast_sub hE] at hV
  refine ⟨fun q hq => ?_, fun e he z hz' => ?_, fun c hc' => ?_⟩
  · obtain ⟨B, hB, hm⟩ := hz q hq
    simp only [edgeZoneBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [DBox.mem] at hm <;> push_cast [Nat.cast_sub hE] at hm <;> omega
  · obtain ⟨B, hB, hm⟩ := hjk e he z hz'
    simp only [edgeJunkBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [DBox.mem] at hm <;> push_cast [Nat.cast_sub hE] at hm <;> omega
  · have hw := hc c hc'
    simp only [edgeCellsUV, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
    push_cast [Nat.cast_sub hE] at hw
    rcases hw with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> constructor <;> omega

/-- Ahead of a head heading south-east, in lane and along. -/
theorem ahead_iff (t q : Pos) :
    Ahead ⟨3, t⟩ q ↔ dv t ≤ dv q ∧ du t - 9 ≤ du q ∧ du q ≤ du t + 19 := by
  have h3 : (-3 : Heading) = 1 := by decide
  simp only [Ahead, Motion.apply, inv_def, h3, rotate_one, du, dv, Prod.fst_add, Prod.snd_add,
    Prod.fst_neg, Prod.snd_neg]
  omega

theorem ahead_mul (g e : Motion) (c : Pos) : Ahead (g * e) (g.apply c) ↔ Ahead e c := by
  simp only [Ahead, mul_inv_rev, Motion.apply_mul, Motion.apply_inv_left]

/-- The cells of node or sink `i` of level `l'`, in lane and along. -/
theorem node_cell_coords (p : Program) {l' i' : ℕ} {x : Pos}
    (hx : x ∈ nodeCells (p.frame l' i') ∨ x = nodeSwitch (p.frame l' i') ∨
      x ∈ sinkCells (p.frame l' i')) :
    2 * (l' : ℤ) + 500 * i' - 238 ≤ du x ∧ du x ≤ 2 * l' + 500 * i' + 181 ∧
      p.along l' - 140 ≤ dv x ∧ dv x ≤ p.along l' + 100 := by
  have hl := p.laneOf_frame l' i'
  have ha := p.alongOf_frame l' i'
  have hf : p.frame l' i' = ⟨0, (p.frame l' i').trans⟩ := rfl
  obtain ⟨c, hc, rfl⟩ : ∃ c, (nodeCellsBox.mem c ∨ sinkCellsBox.mem c) ∧
      x = (p.frame l' i').apply c := by
    rcases hx with hx | rfl | hx
    · rw [nodeCells_eq, Finset.mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨c, Or.inl (nodeAll_box c (mem_nodeAll_cells hc)), rfl⟩
    · exact ⟨_, Or.inl (nodeAll_box _ mem_nodeAll_switch),
        nodeSwitch_eq _⟩
    · rw [sinkCells_eq, Finset.mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨c, Or.inr (sinkCells_box c hc), rfl⟩
  rw [hf]
  simp only [laneOf, alongOf] at hl ha
  rcases hc with hc | hc
  · have := mem_translate hc (p.frame l' i').trans
    simp only [DBox.mem, nodeCellsBox, du, dv] at this ⊢
    omega
  · have := mem_translate hc (p.frame l' i').trans
    simp only [DBox.mem, sinkCellsBox, du, dv] at this ⊢
    omega

/-- **An edge visits no cell of a node or sink other than its source node.** -/
theorem edge_avoids_nodes (p : Program) {l j : ℕ} (hj : j < (p.srcs l).length) {l' i' : ℕ}
    (hne : (l', i') ≠ (l, j / 2)) {q x : Pos} (hq : q ∈ zoneList (p.edge l j) (p.srcHead l j))
    (hx : x ∈ nodeCells (p.frame l' i') ∨ x = nodeSwitch (p.frame l' i') ∨
      x ∈ sinkCells (p.frame l' i')) : q ≠ x := by
  rintro rfl
  obtain ⟨h1, h2, h3, h4⟩ := p.node_cell_coords hx
  obtain ⟨g1, g2, g3⟩ := (p.edge_along hj).1 q hq
  have hU := p.srcLane hj
  rcases lt_trichotomy l' l with hl | rfl | hl
  · have := p.along_mono hl
    omega
  · have hi : i' ≠ j / 2 := fun h => hne (by rw [h])
    have hd := Nat.div_add_mod j 2
    have hm := Nat.mod_two_eq_zero_or_one j
    generalize j / 2 = a at hi hd hU
    generalize j % 2 = r at hd hm hU
    rcases Nat.lt_or_gt_of_ne hi with h | h <;> rcases hm with rfl | rfl <;> push_cast at hU <;>
      omega
  · have : p.along (l + 1) ≤ p.along l' := by
      rcases Nat.lt_or_ge (l + 1) l' with h | h
      · have := p.along_mono h; omega
      · rw [show l' = l + 1 by omega]
    omega

/-- **An edge visits no cell of its own source node.** -/
theorem edge_own_node (p : Program) {l j : ℕ} (hj : j < (p.srcs l).length) {q x : Pos}
    (hq : q ∈ zoneList (p.edge l j) (p.srcHead l j))
    (hx : x ∈ nodeCells (p.frame l (j / 2)) ∨ x = nodeSwitch (p.frame l (j / 2))) : q ≠ x := by
  rintro rfl
  obtain ⟨-, h2, h3, h4⟩ := p.node_cell_coords (Or.imp_right Or.inl hx)
  obtain ⟨g1, -, g3⟩ := (p.edge_along hj).1 q hq
  rcases g3 with g3 | g3
  · omega
  -- in the half-strip ahead of the exit, which the node's cells avoid
  have hs := p.srcHead_parts l j
  have hsrc : p.srcHead l j = p.frame l (j / 2) * nodeOut 1 (decide (j % 2 = 0)) := by
    rw [srcHead, nodeOut_mul, (p.srcs_getD hj).1, (p.srcs_getD hj).2]
  obtain ⟨c, hc, rfl⟩ : ∃ c ∈ nodeAll, q = (p.frame l (j / 2)).apply c := by
    rcases hx with hx | rfl
    · rw [nodeCells_eq, Finset.mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨c, mem_nodeAll_cells hc, rfl⟩
    · exact ⟨_, mem_nodeAll_switch, nodeSwitch_eq _⟩
  apply node_cells_exits (decide (j % 2 = 0)) c hc
  rw [← ahead_mul (p.frame l (j / 2)), ← hsrc]
  generalize p.srcHead l j = G at hs g3 g1 ⊢
  obtain ⟨r, t⟩ := G
  obtain ⟨rfl, -, hs2⟩ := hs
  rw [ahead_iff]
  simp only [laneOf, alongOf, du, dv] at g3 g1 hs2 ⊢
  omega

/-- **An edge visits no turn cell of an edge of another channel.** -/
theorem edge_avoids_edges (p : Program) {l j l' j' : ℕ} (hj : j < (p.srcs l).length)
    (hj' : j' < (p.srcs l').length) (hl : l ≠ l') {q : Pos}
    (hq : q ∈ zoneList (p.edge l j) (p.srcHead l j)) :
    q ∉ routeCells (p.edge l' j') (p.srcHead l' j') := by
  intro hc
  obtain ⟨g1, g2, -⟩ := (p.edge_along hj).1 q hq
  obtain ⟨c1, c2⟩ := (p.edge_along hj').2.2 q hc
  rcases Nat.lt_or_gt_of_ne hl with h | h
  · have : p.along (l + 1) ≤ p.along l' := by
      rcases Nat.lt_or_ge (l + 1) l' with h' | h'
      · have := p.along_mono h'; omega
      · rw [show l' = l + 1 by omega]
    omega
  · have : p.along (l' + 1) ≤ p.along l := by
      rcases Nat.lt_or_ge (l' + 1) l with h' | h'
      · have := p.along_mono h'; omega
      · rw [show l = l' + 1 by omega]
    omega

end Program

end Ant
