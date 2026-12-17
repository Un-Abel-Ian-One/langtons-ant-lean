import Lpl.AssemblyFacts

/-!
# Every well-formed program is sound

**`sound_of_wellFormed`**: a well-formed compiled program (every edge's target exists, no node
has more than four in-edges) satisfies `Program.Sound`, with no computation on the program: every
component of its catalogue has its facts (`nodeComp_facts`, `sinkComp_facts`) and its objects are
disjoint (`objects_disjoint_wf`). So, by `reads_sound`, **for every well-formed program and every
input, the ant ends as the head of the sink the program computes** (`reads_wf`).

Each component's facts are assembled from the fixed facts (checked once, in a node's or sink's
frame) and the separations of the previous files.
-/

attribute [local irreducible] Ant.trail

namespace Ant

/-! ## Routes -/

theorem routePast_eq_append : ∀ (Gs : List Piece) (P : Past) (h : Motion),
    routePast P Gs h = routePast [] Gs h ++ P
  | [], P, _ => by simp [routePast]
  | G :: Gs, P, h => by
    simp only [routePast]
    rw [routePast_eq_append Gs (_ :: P), routePast_eq_append Gs [_]]
    simp

theorem mem_routePast_append {A B : List Piece} {h : Motion} {d : Motion × Finset Pos × Box}
    (hd : d ∈ routePast [] (A ++ B) h) :
    d ∈ routePast [] A h ∨ d ∈ routePast [] B (routeEnd A h) := by
  rw [routePast_append, routePast_eq_append B, List.mem_append] at hd
  tauto

theorem routeOK_mono {P : Past} {F F' : Finset Pos} {Gs : List Piece} {h : Motion}
    (hF : F' ⊆ F) (hok : routeOK P F Gs h = true) : routeOK P F' Gs h = true :=
  ((routeOK_union P F' F Gs h).1 (by rwa [Finset.union_eq_right.2 hF])).1

theorem clear_of {P : Past} {q : Pos} (h : ∀ d ∈ P, ∀ z ∈ d.2.1, q ≠ d.1⁻¹.apply z) :
    clear P q := fun d hd hm => h d hd _ hm (by rw [Motion.apply_inv_left])

/-! ## A channel's turn cells are distinct -/

theorem channel_cells_apart {E j j' : ℕ} {V top U₁ U₂ U₁' U₂' T T' : ℤ}
    (_hj : j < E) (hj' : j' < E) (hne : j ≠ j')
    (hsrc : U₁ + 32 ≤ U₂ ∨ U₂ + 32 ≤ U₁) (htgt : U₁' + 32 ≤ U₂' ∨ U₂' + 32 ≤ U₁')
    (hT₁ : top + 64 * j ≤ T ∧ T ≤ top + 64 * j + 3)
    (_hT₂ : top + 64 * j' ≤ T' ∧ T' ≤ top + 64 * j' + 3)
    (htop : U₁ + 120 ≤ top ∧ U₂ + 120 ≤ top ∧ U₁' + 120 ≤ top ∧ U₂' + 120 ≤ top) :
    ∀ w ∈ edgeCellsUV U₁ V T U₁' (30 * j) (30 * (E - 1) + 10),
      ∀ w' ∈ edgeCellsUV U₂ V T' U₂' (30 * j') (30 * (E - 1) + 10), w ≠ w' := by
  have hjj : (j : ℤ) + 1 ≤ j' ∨ (j' : ℤ) + 1 ≤ j := by omega
  simp only [edgeCellsUV, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ne_eq, Prod.mk.injEq]
  push_cast [Nat.cast_sub (show 1 ≤ E by omega)]
  and_intros <;> omega

namespace Program

/-- **Different edges of a channel have different turn cells.** -/
theorem channel_cells_disjoint (p : Program) (hwf : p.wellFormed = true) {l j j' : ℕ}
    (hj : j < (p.srcs l).length) (hj' : j' < (p.srcs l).length) (hne : j ≠ j') {x : Pos}
    (hx : x ∈ routeCells (p.edge l j) (p.srcHead l j)) :
    x ∉ routeCells (p.edge l j') (p.srcHead l j') := by
  intro hx'
  obtain ⟨T, hT1, hT2, -, -, -, -, -, hc⟩ := compiled_edge_regions p l j hj
  obtain ⟨T', hT1', hT2', -, -, -, -, -, hc'⟩ := compiled_edge_regions p l j' hj'
  have hw := hc x hx
  have hw' := hc' x hx'
  rw [(p.srcHead_parts l j').2.2, ← (p.srcHead_parts l j).2.2] at hw'
  have hs1 := p.top_ge l hj
  have hs2 := p.top_ge l hj'
  exact channel_cells_apart hj hj' hne (p.srcLane_apart hj hj' hne) (p.tgtLane_apart hwf hj hj' hne)
    ⟨hT1, hT2⟩ ⟨hT1', hT2'⟩ ⟨hs1.1, hs2.1, hs1.2, hs2.2⟩ _ hw _ hw' rfl

/-! ## The program's parts -/

theorem roadsIn_mem (p : Program) {l i k : ℕ} (hk : k ∈ p.roadsIn l i) : k ∈ entryRoads := by
  cases l with
  | zero =>
    simp only [roadsIn] at hk
    split_ifs at hk
    · rw [List.mem_singleton] at hk; subst hk; simp [entryRoads]
    · cases hk
  | succ l =>
    simp only [roadsIn, List.mem_map] at hk
    obtain ⟨j, -, rfl⟩ := hk
    exact p.roadOf_mem l j

theorem objKeys_cases {p : Program} {o : ℕ × ℕ} (ho : o ∈ p.objKeys) :
    (o.1 < p.levels.length ∧ o.2 < p.width o.1) ∨ (o.1 = p.levels.length ∧ o.2 < p.sinks) := by
  simp only [objKeys, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at ho
  rcases ho with ⟨l, hl, i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl ⟨hl, hi⟩
  · exact Or.inr ⟨rfl, hi⟩

theorem catalogue_cases {p : Program} {c : Comp} (hc : c ∈ p.catalogue) :
    (∃ l i k b, l < p.levels.length ∧ i < p.width l ∧ k ∈ p.roadsIn l i ∧
      c = p.nodeComp l i k b) ∨
    (∃ i k, i < p.sinks ∧ k ∈ p.roadsIn p.levels.length i ∧ c = p.sinkComp i k) := by
  simp only [catalogue, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hc
  rcases hc with ⟨l, hl, i, hi, k, hk, hc⟩ | ⟨i, hi, k, hk, rfl⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inl ⟨l, i, k, false, hl, hi, hk, rfl⟩
    · rw [List.mem_singleton] at hc; exact Or.inl ⟨l, i, k, true, hl, hi, hk, hc⟩
  · exact Or.inr ⟨i, k, hi, hk, rfl⟩

/-- The well-formedness facts, from the check. -/
theorem wf_facts (p : Program) (hwf : p.wellFormed = true) :
    0 < p.width 0 ∧ ∀ l < p.levels.length, ∀ i < p.width l, ∀ b : Bool,
      let j := 2 * i + if b then 0 else 1
      j < (p.srcs l).length ∧
        p.tgtOf l j = (if b then ((p.levels.getD l []).getD i (0, 0)).2
          else ((p.levels.getD l []).getD i (0, 0)).1) ∧
        p.tgtOf l j < p.width (l + 1) := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hwf
  obtain ⟨⟨h0, hw⟩, -⟩ := hwf
  refine ⟨h0, fun l hl i hi b => ?_⟩
  have := hw l hl i hi b (by cases b <;> simp)
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- Edge `j = 2i + (0 or 1)` leaves node `i` on bit `b`. -/
theorem edge_index (b : Bool) (i : ℕ) :
    (2 * i + if b then 0 else 1) / 2 = i ∧
      decide ((2 * i + if b then 0 else 1) % 2 = 0) = b := by
  cases b <;> simp
  omega

/-- The two edges of node `i` of level `l` exist. -/
theorem edges_lt (p : Program) {l i : ℕ} (hl : l < p.levels.length) (hi : i < p.width l) :
    2 * i < (p.srcs l).length ∧ 2 * i + 1 < (p.srcs l).length := by
  rw [srcs_length]
  simp only [width, hl, ↓reduceIte] at hi
  omega

/-- Where a node part ends: the exit for its bit. -/
theorem nodePart_end (p : Program) {l i k : ℕ} (hk : k ∈ entryRoads) (b : Bool)
    (hj : (2 * i + if b then 0 else 1) < (p.srcs l).length) :
    routeEnd (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k) =
      p.srcHead l (2 * i + if b then 0 else 1) ∧
      p.srcHead l (2 * i + if b then 0 else 1) = nodeOut (p.frame l i) b := by
  have he := edge_index b i
  have hsrc : p.srcHead l (2 * i + if b then 0 else 1) = nodeOut (p.frame l i) b := by
    rw [srcHead, (p.srcs_getD hj).1, (p.srcs_getD hj).2, he.1, he.2]
  refine ⟨?_, hsrc⟩
  rw [routeEnd_move, nodePart_end_model k hk b, hsrc, nodeOut_mul (p.frame l i)]

theorem notInB_of_not_mem {D : Finset Pos} {b : Box} {q : Pos} (h : q ∉ D) :
    notInB D b q = true := by
  simp [notInB, h]

theorem mem_nodeObj (p : Program) {l i : ℕ} {sw : Bool} {x : Pos} :
    x ∈ p.nodeObj l i sw ↔
      x ∈ nodeCells (p.frame l i) ∨ (sw = true ∧ x = nodeSwitch (p.frame l i)) ∨
        x ∈ routeCells (p.edge l (2 * i)) (p.srcHead l (2 * i)) ∨
        x ∈ routeCells (p.edge l (2 * i + 1)) (p.srcHead l (2 * i + 1)) := by
  unfold nodeObj
  cases sw
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_union, false_and,
      false_or, or_assoc]
  · simp only [↓reduceIte, Finset.mem_union, Finset.mem_singleton, true_and, or_assoc]

/-- The edge a node component leaves on is one of its node's two edges. -/
theorem edge_of_node (b : Bool) (i : ℕ) :
    (2 * i + if b then 0 else 1) = 2 * i ∨ (2 * i + if b then 0 else 1) = 2 * i + 1 := by
  cases b <;> simp

/-- The junk of a node component: its node part's, then its edge's. -/
theorem nodeComp_junk (p : Program) {l i k : ℕ} (hk : k ∈ entryRoads) (b : Bool)
    (hj : (2 * i + if b then 0 else 1) < (p.srcs l).length) {d : Motion × Finset Pos × Box}
    (hd : d ∈ (p.nodeComp l i k b).past) :
    d ∈ routePast [] (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k) ∨
      d ∈ routePast [] (p.edge l (2 * i + if b then 0 else 1))
        (p.srcHead l (2 * i + if b then 0 else 1)) := by
  have h := mem_routePast_append (A := nodeRoute k (mergeTime k) b)
    (B := p.edge l (2 * i + if b then 0 else 1)) (h := p.frame l i * mergeEntry k) hd
  rwa [(p.nodePart_end hk b hj).1] at h

/-- The cells of a node part are the node's (with the switch cell when it reads 1). -/
theorem nodePart_cells (p : Program) {l i k : ℕ} (hk : k ∈ entryRoads) (b : Bool) {x : Pos}
    (hx : x ∈ routeCells (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k)) :
    x ∈ nodeCells (p.frame l i) ∨ (b = true ∧ x = nodeSwitch (p.frame l i)) := by
  rw [routeCells_move, Finset.mem_image] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  have := nodePart_cells_model k hk b hc
  rw [nodeCells_eq, nodeSwitch_eq]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty] at this
    exact Or.inl (Finset.mem_image_of_mem _ this)
  · simp only [↓reduceIte, Finset.mem_union, Finset.mem_singleton] at this
    rcases this with h | rfl
    · exact Or.inl (Finset.mem_image_of_mem _ h)
    · exact Or.inr ⟨rfl, rfl⟩

/-- A node's cells the node part does not use are the moved `nodeForeign` cells. -/
theorem nodeForeign_cover (p : Program) {l i k : ℕ} (b : Bool) {x : Pos}
    (hx : x ∈ nodeCells (p.frame l i) ∨ (b = true ∧ x = nodeSwitch (p.frame l i)))
    (hn : x ∉ routeCells (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k)) :
    x ∈ (nodeForeign k b).image (p.frame l i).apply := by
  rw [routeCells_move, Finset.mem_image] at hn
  rw [Finset.mem_image]
  rcases hx with hx | ⟨rfl, rfl⟩
  · rw [nodeCells_eq, Finset.mem_image] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    refine ⟨c, ?_, rfl⟩
    simp only [nodeForeign, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨Or.inl hc, fun h => hn ⟨c, h, rfl⟩⟩
  · refine ⟨nodeSwitch 1, ?_, (nodeSwitch_eq _).symm⟩
    simp only [nodeForeign, ↓reduceIte, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_singleton, or_true, true_and]
    exact fun h => hn ⟨_, h, (nodeSwitch_eq _).symm⟩

/-- **The facts of a node component**, for every well-formed program. -/
theorem nodeComp_facts (p : Program) (hwf : p.wellFormed = true) {l i k : ℕ} (b : Bool)
    (hl : l < p.levels.length) (hi : i < p.width l) (hk : k ∈ p.roadsIn l i) :
    CompFacts p (p.nodeComp l i k b) := by
  have hk' := p.roadsIn_mem hk
  obtain ⟨hj2, hj2'⟩ := p.edges_lt hl hi
  have hj : (2 * i + if b then 0 else 1) < (p.srcs l).length := by cases b <;> simpa
  obtain ⟨hend, hsrc⟩ := p.nodePart_end hk' b hj
  have hji := (edge_index b i).1
  have hjb := (edge_index b i).2
  have hjj := edge_of_node b i
  generalize hjdef : (2 * i + if b then 0 else 1) = j at hj hend hsrc hji hjb hjj
  have hPs : (p.nodeComp l i k b).Ps = nodeRoute k (mergeTime k) b ++ p.edge l j := by
    rw [← hjdef]; rfl
  have hh : (p.nodeComp l i k b).h = p.frame l i * mergeEntry k := rfl
  have hown : (p.nodeComp l i k b).own = p.nodeObj l i b := rfl
  have he : (p.nodeComp l i k b).e = p.tgtHead l j := by rw [← hjdef]; rfl
  have hF : (p.nodeComp l i k b).F = p.nodeObj l i b \
      (routeCells (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k) ∪
        routeCells (p.edge l j) (p.srcHead l j)) := by
    simp only [Comp.F, hPs, hh, hown, routeCells_append, hend]
  have hzone : ∀ q, q ∈ zoneList (p.nodeComp l i k b).Ps (p.nodeComp l i k b).h ↔
      q ∈ zoneList (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k) ∨
        q ∈ zoneList (p.edge l j) (p.srcHead l j) := by
    intro q; rw [hPs, hh, zoneList_append, hend, List.mem_append]
  -- the edge's own route check, from any head heading south-east
  have hE0 : routeOK [] ∅ (p.edge l j) (p.srcHead l j) = true := by
    obtain ⟨u, d, n, T, heq, -⟩ := p.edge_lengths l j hj
    have hrot := (p.srcHead_parts l j).1
    have hs3 : p.srcHead l j = ⟨3, (p.srcHead l j).trans⟩ := Motion.ext hrot rfl
    rw [heq, hs3]
    exact edge_routeOK _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- its own route check
    rw [hF, hPs, hh, routeOK_append, hend]
    constructor
    · have hbase : routeOK [] ((nodeForeign k b).image (p.frame l i).apply)
          (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k) = true := by
        have := routeOK_move (p.frame l i) (nodeRoute k (mergeTime k) b) [] (nodeForeign k b)
          (mergeEntry k)
        rw [show shiftPast (p.frame l i) [] = [] from rfl] at this
        rw [this]
        exact nodePart_ok_model k hk' b
      have hY := (routeOK_union [] ((nodeForeign k b).image (p.frame l i).apply)
        (routeCells (p.edge l (2 * i)) (p.srcHead l (2 * i)) ∪
          routeCells (p.edge l (2 * i + 1)) (p.srcHead l (2 * i + 1)))
        (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k)).2
        ⟨hbase, fun q hq hq' => by
          rcases Finset.mem_union.1 hq' with h | h
          · exact p.nodePart_avoids_edges hk' b hj2 hq h
          · exact p.nodePart_avoids_edges hk' b hj2' hq h⟩
      refine routeOK_mono (fun x hx => ?_) hY
      rcases Finset.mem_union.1 hx with hx | hx
      · rcases hjj with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hx)
      · rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hx
        obtain ⟨hx1, hn1, -⟩ := hx
        rw [mem_nodeObj] at hx1
        rcases hx1 with hx1 | hx1 | hx1 | hx1
        · exact Finset.mem_union_left _ (p.nodeForeign_cover b (Or.inl hx1) hn1)
        · exact Finset.mem_union_left _ (p.nodeForeign_cover b (Or.inr hx1) hn1)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx1)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hx1)
    · have h1 := (routeOK_past_append ∅
        (routePast [] (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k))
        (p.edge l j) [] (p.srcHead l j)).2 ⟨hE0, fun q hq d hd => notInB_of_not_mem fun hm => by
          have := p.edge_clear_own_node hj hk' hq (by rw [hji, hjb]; exact hd) hm
          rw [Motion.apply_inv_left] at this
          exact this rfl⟩
      rw [List.nil_append] at h1
      have h2 := (routeOK_union
        (routePast [] (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k)) ∅
        (p.nodeObj l i b \ (routeCells (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k) ∪
          routeCells (p.edge l j) (p.srcHead l j))) (p.edge l j) (p.srcHead l j)).2
        ⟨h1, fun q hq hq' => by
        rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hq'
        obtain ⟨hx1, -, hn2⟩ := hq'
        rw [mem_nodeObj] at hx1
        rcases hx1 with hx1 | ⟨-, hx1⟩ | hx1 | hx1
        · exact p.edge_own_node hj hq (Or.inl (hji ▸ hx1)) rfl
        · exact p.edge_own_node hj hq (Or.inr (hji ▸ hx1)) rfl
        · by_cases hjx : j = 2 * i
          · exact hn2 (hjx ▸ hx1)
          · exact p.channel_edges_apart hwf hj hj2 hjx q hq hx1
        · by_cases hjx : j = 2 * i + 1
          · exact hn2 (hjx ▸ hx1)
          · exact p.channel_edges_apart hwf hj hj2' hjx q hq hx1⟩
      rwa [Finset.empty_union] at h2
  · -- its cells are its object's
    intro x hx
    rw [hPs, hh, routeCells_append, hend, Finset.mem_union] at hx
    rw [hown, mem_nodeObj]
    rcases hx with hx | hx
    · rcases p.nodePart_cells hk' b hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hjj with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr hx))
  · -- where it ends
    rw [hPs, hh, he, routeEnd_append, hend, p.edge_end_ok l j hj]
  · -- it avoids the other objects
    intro q hq o ho hne hx
    rw [hzone] at hq
    have hne' : o ≠ (l, i) := by rwa [show (p.nodeComp l i k b).obj = (l, i) from rfl] at hne
    obtain ⟨l', i'⟩ := o
    rcases p.objKeys_cases ho with ⟨hl', hi'⟩ | ⟨rfl, hi'⟩
    · simp only [objAll, show (l', i').1 < p.levels.length from hl', ↓reduceIte] at hx
      rw [mem_nodeObj] at hx
      obtain ⟨he2, he2'⟩ := p.edges_lt hl' hi'
      rcases hq with hq | hq
      · rcases hx with hx | ⟨-, hx⟩ | hx | hx
        · exact p.nodePart_avoids_nodes hk' b hne' hq (Or.inl hx) rfl
        · exact p.nodePart_avoids_nodes hk' b hne' hq (Or.inr (Or.inl hx)) rfl
        · exact p.nodePart_avoids_edges hk' b he2 hq hx
        · exact p.nodePart_avoids_edges hk' b he2' hq hx
      · have hne'' : (l', i') ≠ (l, j / 2) := by rwa [hji]
        rcases hx with hx | ⟨-, hx⟩ | hx | hx
        · exact p.edge_avoids_nodes hj hne'' hq (Or.inl hx) rfl
        · exact p.edge_avoids_nodes hj hne'' hq (Or.inr (Or.inl hx)) rfl
        all_goals
          by_cases hll : l = l'
          · subst hll
            have hii : i' ≠ i := fun h => hne' (by rw [h])
            refine p.channel_edges_apart hwf hj (by assumption) ?_ q hq hx
            omega
          · exact p.edge_avoids_edges hj (by assumption) hll hq hx
    · simp only [objAll, lt_irrefl, ↓reduceIte] at hx
      have hne'' : (p.levels.length, i') ≠ (l, i) := fun h => by
        simp only [Prod.mk.injEq] at h; omega
      rcases hq with hq | hq
      · exact p.nodePart_avoids_nodes hk' b hne'' hq (Or.inr (Or.inr hx)) rfl
      · exact p.edge_avoids_nodes hj (by rwa [hji]) hq (Or.inr (Or.inr hx)) rfl
  · -- it avoids the junk of earlier stages
    intro q hq c' hc' hlt
    rw [hzone] at hq
    rw [show (p.nodeComp l i k b).stage = l from rfl] at hlt
    rcases p.catalogue_cases hc' with ⟨l', i', k', b', hl', hi', hk2, rfl⟩ | ⟨i', k', -, -, rfl⟩
    · have hk2' := p.roadsIn_mem hk2
      obtain ⟨g2, g2'⟩ := p.edges_lt hl' hi'
      have hj' : (2 * i' + if b' then 0 else 1) < (p.srcs l').length := by cases b' <;> simpa
      rw [show (p.nodeComp l' i' k' b').stage = l' from rfl] at hlt
      refine clear_of fun d hd z hz => ?_
      rcases p.nodeComp_junk hk2' b' hj' hd with hd | hd
      · rcases hq with hq | hq
        · exact p.nodePart_clear_nodes hk' b hk2' b' hlt hq hd hz
        · exact (p.edge_clear_earlier hj hq).1 hk2' b' hlt d hd z hz
      · rcases hq with hq | hq
        · exact p.nodePart_clear_edges hk' b hj' hlt hq hd hz
        · exact (p.edge_clear_earlier hj hq).2 hj' hlt d hd z hz
    · exact absurd hlt
        (by simp only [show (p.sinkComp i' k').stage = p.levels.length from rfl]; omega)
  · -- not a sink
    intro hs
    exact absurd hs (by simp [nodeComp])

/-- **The facts of a sink component**, for every well-formed program. -/
theorem sinkComp_facts (p : Program) {i k : ℕ} (hk : k ∈ p.roadsIn p.levels.length i) :
    CompFacts p (p.sinkComp i k) := by
  have hk' := p.roadsIn_mem hk
  obtain ⟨hok, hsub, hend, -, -, -⟩ := sink_facts k hk'
  have hzone : zoneList (p.sinkComp i k).Ps (p.sinkComp i k).h =
      zoneList (sinkRoute k) (p.frame p.levels.length i * mergeEntry k) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- its own route check, moved from the sink's frame
    change routeOK [] (sinkCells (p.frame p.levels.length i) \
      routeCells (sinkRoute k) (p.frame p.levels.length i * mergeEntry k)) (sinkRoute k)
        (p.frame p.levels.length i * mergeEntry k) = true
    rw [sinkCells_eq, routeCells_move,
      ← Finset.image_sdiff_of_injOn (Motion.apply_injective _).injOn hsub]
    have := routeOK_move (p.frame p.levels.length i) (sinkRoute k) []
      (sinkCells 1 \ routeCells (sinkRoute k) (mergeEntry k)) (mergeEntry k)
    rw [show shiftPast (p.frame p.levels.length i) [] = [] from rfl] at this
    rw [this]
    exact hok
  · -- its cells are its own
    change routeCells (sinkRoute k) (p.frame p.levels.length i * mergeEntry k) ⊆
      sinkCells (p.frame p.levels.length i)
    rw [routeCells_move, sinkCells_eq]
    exact Finset.image_subset_image hsub
  · -- where it ends
    change routeEnd (sinkRoute k) (p.frame p.levels.length i * mergeEntry k) =
      sinkHead (p.frame p.levels.length i)
    rw [routeEnd_move, hend, sinkHead_frame]
  · -- it avoids the other objects
    intro q hq o ho hne hx
    rw [hzone] at hq
    have hne' : o ≠ (p.levels.length, i) := by
      rwa [show (p.sinkComp i k).obj = (p.levels.length, i) from rfl] at hne
    obtain ⟨l', i'⟩ := o
    rcases p.objKeys_cases ho with ⟨hl', hi'⟩ | ⟨rfl, hi'⟩
    · simp only [objAll, show (l', i').1 < p.levels.length from hl', ↓reduceIte] at hx
      rw [mem_nodeObj] at hx
      obtain ⟨he2, he2'⟩ := p.edges_lt hl' hi'
      rcases hx with hx | ⟨-, hx⟩ | hx | hx
      · exact p.sink_avoids_nodes hk' hne' hq (Or.inl hx) rfl
      · exact p.sink_avoids_nodes hk' hne' hq (Or.inr (Or.inl hx)) rfl
      · exact p.sink_avoids_edges hk' he2 hq hx
      · exact p.sink_avoids_edges hk' he2' hq hx
    · simp only [objAll, lt_irrefl, ↓reduceIte] at hx
      exact p.sink_avoids_nodes hk' hne' hq (Or.inr (Or.inr hx)) rfl
  · -- it avoids the junk of earlier stages
    intro q hq c' hc' hlt
    rw [hzone] at hq
    rw [show (p.sinkComp i k).stage = p.levels.length from rfl] at hlt
    rcases p.catalogue_cases hc' with ⟨l', i', k', b', hl', hi', hk2, rfl⟩ | ⟨i', k', -, -, rfl⟩
    · have hk2' := p.roadsIn_mem hk2
      obtain ⟨g2, g2'⟩ := p.edges_lt hl' hi'
      have hj' : (2 * i' + if b' then 0 else 1) < (p.srcs l').length := by cases b' <;> simpa
      refine clear_of fun d hd z hz => ?_
      rcases p.nodeComp_junk hk2' b' hj' hd with hd | hd
      · exact p.sink_clear_nodes hk' hk2' b' hl' hq hd hz
      · exact p.sink_clear_edges hk' hj' hq hd hz
    · exact absurd hlt
        (by simp only [show (p.sinkComp i' k').stage = p.levels.length from rfl]; omega)
  · -- its final road is clear
    intro _
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := p.sink_road_clear i
    have he : (p.sinkComp i k).e = sinkHead (p.frame p.levels.length i) := rfl
    rw [he]
    refine ⟨fun c' hc' x hx => ?_, fun o ho hne x hx => ?_, fun x hx => ?_⟩
    · refine clear_of fun d hd z hz hxz => ?_
      rcases p.catalogue_cases hc' with ⟨l', i', k', b', hl', hi', hk2, rfl⟩ |
          ⟨i', k', -, hk2, rfl⟩
      · have hk2' := p.roadsIn_mem hk2
        obtain ⟨g2, g2'⟩ := p.edges_lt hl' hi'
        have hj' : (2 * i' + if b' then 0 else 1) < (p.srcs l').length := by
          cases b' <;> simpa
        rcases p.nodeComp_junk hk2' b' hj' hd with hd | hd
        · exact r1 hk2' b' hl' d hd z hz (hxz ▸ hx)
        · exact r2 hj' d hd z hz (hxz ▸ hx)
      · exact r3 (p.roadsIn_mem hk2) d hd z hz (hxz ▸ hx)
    · have hne' : o ≠ (p.levels.length, i) := by
        rwa [show (p.sinkComp i k).obj = (p.levels.length, i) from rfl] at hne
      obtain ⟨l', i'⟩ := o
      rcases p.objKeys_cases ho with ⟨hl', hi'⟩ | ⟨rfl, hi'⟩
      · simp only [objAll, show (l', i').1 < p.levels.length from hl', ↓reduceIte] at hx
        rw [mem_nodeObj] at hx
        obtain ⟨he2, he2'⟩ := p.edges_lt hl' hi'
        rcases hx with hx | ⟨-, hx⟩ | hx | hx
        · exact r4 hl'.le hne' x (Or.inl hx)
        · exact r4 hl'.le hne' x (Or.inr (Or.inl hx))
        · exact r5 he2 x hx
        · exact r5 he2' x hx
      · simp only [objAll, lt_irrefl, ↓reduceIte] at hx
        exact r4 le_rfl hne' x (Or.inr (Or.inr hx))
    · exact r6 x (Finset.mem_sdiff.1 hx).1

/-! ## Objects are disjoint -/

/-- The parts of an object: its node's (or sink's) own cells, or a turn cell of one of its edges. -/
theorem objAll_parts (p : Program) {o : ℕ × ℕ} (ho : o ∈ p.objKeys) {x : Pos}
    (hx : x ∈ p.objAll o) :
    (x ∈ nodeCells (p.frame o.1 o.2) ∨ x = nodeSwitch (p.frame o.1 o.2) ∨
        x ∈ sinkCells (p.frame o.1 o.2)) ∨
      ∃ j, j / 2 = o.2 ∧ j < (p.srcs o.1).length ∧
        x ∈ routeCells (p.edge o.1 j) (p.srcHead o.1 j) := by
  rcases p.objKeys_cases ho with ⟨hl, hi⟩ | ⟨hl, -⟩
  · simp only [objAll, hl, ↓reduceIte] at hx
    rw [mem_nodeObj] at hx
    obtain ⟨he2, he2'⟩ := p.edges_lt hl hi
    rcases hx with hx | ⟨-, hx⟩ | hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr (Or.inl hx))
    · exact Or.inr ⟨2 * o.2, by omega, he2, hx⟩
    · exact Or.inr ⟨2 * o.2 + 1, by omega, he2', hx⟩
  · simp only [objAll, hl, lt_irrefl, ↓reduceIte] at hx
    exact Or.inl (Or.inr (Or.inr (hl ▸ hx)))

/-- **The objects of a well-formed program are disjoint.** -/
theorem objects_disjoint_wf (p : Program) (hwf : p.wellFormed = true) {o₁ o₂ : ℕ × ℕ}
    (h₁ : o₁ ∈ p.objKeys) (h₂ : o₂ ∈ p.objKeys) (hne : o₁ ≠ o₂) :
    Disjoint (p.objAll o₁) (p.objAll o₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨l, i⟩ := o₁
  obtain ⟨l', i'⟩ := o₂
  rcases p.objAll_parts h₁ hx1 with hc1 | ⟨j, hji, hj, hc1⟩ <;>
    rcases p.objAll_parts h₂ hx2 with hc2 | ⟨j', hji', hj', hc2⟩
  · obtain ⟨a1, a2, a3, a4⟩ := p.node_cell_coords hc1
    obtain ⟨b1, b2, b3, b4⟩ := p.node_cell_coords hc2
    dsimp only at a1 a2 a3 a4 b1 b2 b3 b4
    rcases lt_trichotomy l l' with hl | rfl | hl
    · have := p.along_mono hl; omega
    · have hii : i ≠ i' := fun h => hne (by rw [h])
      rcases Nat.lt_or_gt_of_ne hii with h | h <;> omega
    · have := p.along_mono hl; omega
  · obtain ⟨a1, a2, a3, a4⟩ := p.node_cell_coords hc1
    obtain ⟨b1, b2⟩ := (p.edge_along hj').2.2 x hc2
    dsimp only at a3 a4 b1 b2
    rcases lt_trichotomy l l' with hl | rfl | hl
    · have := p.along_mono hl; omega
    · omega
    · have := p.along_le_of_lt hl; omega
  · obtain ⟨a1, a2, a3, a4⟩ := p.node_cell_coords hc2
    obtain ⟨b1, b2⟩ := (p.edge_along hj).2.2 x hc1
    dsimp only at a3 a4 b1 b2
    rcases lt_trichotomy l' l with hl | rfl | hl
    · have := p.along_mono hl; omega
    · omega
    · have := p.along_le_of_lt hl; omega
  · obtain ⟨a1, a2⟩ := (p.edge_along hj).2.2 x hc1
    obtain ⟨b1, b2⟩ := (p.edge_along hj').2.2 x hc2
    dsimp only at hji hji' hj hj' a1 a2 b1 b2 hc1 hc2
    rcases lt_trichotomy l l' with hl | rfl | hl
    · have := p.along_le_of_lt hl; omega
    · have hjj : j ≠ j' := by
        rintro rfl
        exact hne (by rw [← hji, ← hji'])
      exact p.channel_cells_disjoint hwf hj hj' hjj hc1 hc2
    · have := p.along_le_of_lt hl; omega

/-! ## Every well-formed program -/

/-- **Every well-formed program is sound**, with no computation on the program. -/
theorem sound_of_wellFormed (p : Program) (hwf : p.wellFormed = true) : p.Sound where
  wf := p.wf_facts hwf
  disj := p.objects_disjoint_wf hwf
  comps := fun hc => by
    rcases p.catalogue_cases hc with ⟨l, i, k, b, hl, hi, hk, rfl⟩ | ⟨i, k, -, hk, rfl⟩
    · exact p.nodeComp_facts hwf b hl hi hk
    · exact p.sinkComp_facts hk

/-- **The ant runs every well-formed program, for every input**: it ends as the head of the sink
`p.eval xs`, on that head's whole road. -/
theorem reads_wf (p : Program) (hwf : p.wellFormed = true) (xs : List Bool) :
    Known (onRoad (p.outHead xs)) (seed.move (p.outHead xs))
      (run (routeTime (p.route xs)) (p.start xs)) :=
  reads_sound p (sound_of_wellFormed p hwf) xs

/-- **And it runs away on a highway.** -/
theorem highway_wf (p : Program) (hwf : p.wellFormed = true) (xs : List Bool) :
    IsHighway (run (routeTime (p.route xs)) (p.start xs)) 0 104 :=
  highway_sound p (sound_of_wellFormed p hwf) xs

end Program

end Ant
