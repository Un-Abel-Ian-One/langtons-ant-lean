import Lpl.EdgeOK
import Lpl.EdgeEnd

/-!
# Where an edge runs, in lane and along

An edge from a head heading south-east at lane `U`, along `V` (first road `s₀`, up `u`, middle road
`s`, down `d`, last road `n`) has its track at lane `T = U + 74 + 4u`, reaches its target lane
`U' = T - 100 - 4d` and ends along `V' = V + 174 + 4(s₀ + s + n)`. Its nine pieces visit cells in
nine boxes (`edgeZoneBoxes`), leave junk in nine boxes (`edgeJunkBoxes`), and its four turn cells
are at fixed places (`edgeCellsUV`), all given by `U, V, T, U', V', s₀, s`
(`edge_regions`). **`compiled_edge_regions`**: the same for every edge of a compiled program, with
the track between `top + 64 j` and `top + 64 j + 3`.

These boxes are what the separation arguments compare: the edges of a channel, by column (`120`
along apart), track (`64` lanes apart) and node (`500` lanes apart).
-/

namespace Ant

/-- The boxes the nine pieces of an edge visit (lane `U`, along `V` at the start, track `T`, target
lane `U'` and along `V'`). -/
def edgeZoneBoxes (U V T U' V' : ℤ) (s₀ s : ℕ) : List DBox :=
  let A := V + 4 * (s₀ : ℤ)
  let S := 4 * (s : ℤ)
  [⟨U - 3, U + 7, V, A + 6⟩, ⟨U - 9, U + 19, A, A + 86⟩, ⟨U + 13, T - 55, A + 76, A + 86⟩,
    ⟨T - 61, T + 41, A + 30, A + 106⟩, ⟨T - 3, T + 7, A + 100, A + 106 + S⟩,
    ⟨T - 23, T + 53, A + 100 + S, A + 202 + S⟩, ⟨U' + 77, T - 17, A + S + 158, A + S + 168⟩,
    ⟨U' - 3, U' + 83, A + S + 152, A + S + 180⟩, ⟨U' - 3, U' + 7, A + S + 174, V' + 6⟩]

/-- The boxes the nine pieces of an edge leave junk in. -/
def edgeJunkBoxes (U V T U' V' : ℤ) (s₀ s : ℕ) : List DBox :=
  let A := V + 4 * (s₀ : ℤ)
  let S := 4 * (s : ℤ)
  [⟨U - 3, U + 7, V, A - 1⟩, ⟨U - 9, U + 12, A, A + 86⟩, ⟨U + 13, T - 62, A + 76, A + 86⟩,
    ⟨T - 61, T + 41, A + 30, A + 99⟩, ⟨T - 3, T + 7, A + 100, A + 99 + S⟩,
    ⟨T - 16, T + 53, A + 100 + S, A + 202 + S⟩, ⟨U' + 84, T - 17, A + S + 158, A + S + 168⟩,
    ⟨U' - 3, U' + 83, A + S + 152, A + S + 173⟩, ⟨U' - 3, U' + 7, A + S + 174, V' - 1⟩]

/-- The lane and along of an edge's four turn cells. -/
def edgeCellsUV (U V T U' : ℤ) (s₀ s : ℕ) : List (ℤ × ℤ) :=
  let A := V + 4 * (s₀ : ℤ)
  let S := 4 * (s : ℤ)
  [(U + 2, A + 84), (T + 21, A + 83), (T, A + S + 182), (U' - 1, A + S + 163)]

/-! ## From the pieces to the route -/

theorem zone_mem_placed : ∀ (Gs : List Piece) (h : Motion), (∀ G ∈ Gs, G.valid = true) →
    ∀ q ∈ zoneList Gs h, ∃ b ∈ placed Gs h, b.zone.mem q
  | [], _, _, q, hq => by simp [zoneList] at hq
  | G :: Gs, h, hv, q, hq => by
    simp only [zoneList, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨q', hq', rfl⟩ | hq
    · exact ⟨_, List.mem_cons_self,
        DBox.mem_move ((G.in_boxes (hv G List.mem_cons_self)).1 q' hq') _⟩
    · obtain ⟨b, hb, hm⟩ :=
        zone_mem_placed Gs _ (fun G' hG' => hv G' (List.mem_cons_of_mem _ hG')) q hq
      exact ⟨b, List.mem_cons_of_mem _ hb, hm⟩

theorem junk_mem_placed : ∀ (Gs : List Piece) (P : Past) (h : Motion),
    (∀ G ∈ Gs, G.valid = true) → ∀ d ∈ routePast P Gs h,
      d ∈ P ∨ ∃ b ∈ placed Gs h, ∀ x ∈ d.2.1, b.junk.mem (d.1⁻¹.apply x)
  | [], _, _, _, d, hd => Or.inl hd
  | G :: Gs, P, h, hv, d, hd => by
    rcases junk_mem_placed Gs _ _ (fun G' hG' => hv G' (List.mem_cons_of_mem _ hG')) d hd with
      hd | ⟨b, hb, hm⟩
    · rcases List.mem_cons.1 hd with rfl | hd
      · refine Or.inr ⟨_, List.mem_cons_self, fun x hx => ?_⟩
        rw [inv_inv]
        exact DBox.mem_move ((G.in_boxes (hv G List.mem_cons_self)).2 x hx) _
      · exact Or.inl hd
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hm⟩

/-! ## An edge -/

theorem edge_valid (s₀ u s d n : ℕ) : ∀ G ∈ edgePieces s₀ u s d n, G.valid = true := by
  simp [edgePieces, laneUp, laneDown, Piece.valid]

/-- The placed boxes of an edge, in lane and along. -/
theorem placed_edge (x y : ℤ) (s₀ u s d n : ℕ) :
    (placed (edgePieces s₀ u s d n) ⟨3, (x, y)⟩).map Placed.zone =
        edgeZoneBoxes (x + y) (x - y) (x + y + 74 + 4 * u) (x + y + 74 + 4 * u - 100 - 4 * d)
          (x - y + 174 + 4 * (s₀ + s + n)) s₀ s ∧
      (placed (edgePieces s₀ u s d n) ⟨3, (x, y)⟩).map Placed.junk =
        edgeJunkBoxes (x + y) (x - y) (x + y + 74 + 4 * u) (x + y + 74 + 4 * u - 100 - 4 * d)
          (x - y + 174 + 4 * (s₀ + s + n)) s₀ s := by
  simp (config := {decide := true}) only [edgePieces, laneUp, laneDown, List.cons_append,
    List.nil_append, placed, Piece.start, inv_one, mul_one, Piece.out, SE_fwd, SE_gL, NE_fwd,
    NE_gR, SE_gR, SW_fwd, SW_gL, List.map_cons, List.map_nil, Piece.zoneBox, Piece.junkBox,
    DBox.move, DBox.rot, turnLZone, turnLJunk, turnRZone, turnRJunk, du, dv, Prod.mk_add_mk,
    ↓reduceIte, edgeZoneBoxes, edgeJunkBoxes, List.cons.injEq, DBox.mk.injEq, and_true]
  and_intros <;> push_cast <;> ring

theorem edge_cells (x y : ℤ) (s₀ u s d n : ℕ) :
    ∀ c ∈ routeCells (edgePieces s₀ u s d n) ⟨3, (x, y)⟩,
      (du c, dv c) ∈ edgeCellsUV (x + y) (x - y) (x + y + 74 + 4 * u)
        (x + y + 74 + 4 * u - 100 - 4 * d) s₀ s := by
  simp (config := {decide := true}) only [edgePieces, laneUp, laneDown, List.cons_append,
    List.nil_append, routeCells, Piece.start, inv_one, mul_one, Piece.out, SE_fwd, SE_gL, NE_fwd,
    NE_gR, SE_gR, SW_fwd, SW_gL, Piece.cells, Finset.image_empty, Finset.image_singleton,
    Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton]
  intro c hc
  rcases hc with rfl | rfl | rfl | rfl
  all_goals
    simp only [Motion.apply, rotate_two, rotate_three, rotate_zero, cellL, cellR, Prod.mk_add_mk,
      edgeCellsUV, du, dv, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    push_cast
    omega

/-- **Where an edge runs**: its visited cells, its junk and its turn cells, in lane and along. -/
theorem edge_regions {x y U V T U' V' : ℤ} {s₀ u s d n : ℕ} (hU : U = x + y) (hV : V = x - y)
    (hT : T = U + 74 + 4 * u) (hU' : U' = T - 100 - 4 * d)
    (hV' : V' = V + 174 + 4 * ((s₀ : ℤ) + s + n)) :
    (∀ q ∈ zoneList (edgePieces s₀ u s d n) ⟨3, (x, y)⟩,
        ∃ B ∈ edgeZoneBoxes U V T U' V' s₀ s, B.mem q) ∧
      (∀ e ∈ routePast [] (edgePieces s₀ u s d n) ⟨3, (x, y)⟩, ∀ z ∈ e.2.1,
        ∃ B ∈ edgeJunkBoxes U V T U' V' s₀ s, B.mem (e.1⁻¹.apply z)) ∧
      ∀ c ∈ routeCells (edgePieces s₀ u s d n) ⟨3, (x, y)⟩,
        (du c, dv c) ∈ edgeCellsUV U V T U' s₀ s := by
  subst hU hV hT hU' hV'
  obtain ⟨hz, hj⟩ := placed_edge x y s₀ u s d n
  refine ⟨fun q hq => ?_, fun e he z hz' => ?_, by
    simpa only [add_assoc] using edge_cells x y s₀ u s d n⟩
  · obtain ⟨b, hb, hm⟩ := zone_mem_placed _ _ (edge_valid s₀ u s d n) q hq
    refine ⟨b.zone, ?_, hm⟩
    rw [show (x + y + 74 + 4 * (u : ℤ) - 100 - 4 * d) = x + y + 74 + 4 * u - 100 - 4 * d from rfl,
      ← hz]
    exact List.mem_map_of_mem hb
  · rcases junk_mem_placed _ [] _ (edge_valid s₀ u s d n) e he with he | ⟨b, hb, hm⟩
    · cases he
    · exact ⟨b.junk, by rw [← hj]; exact List.mem_map_of_mem hb, hm z hz'⟩

/-- **Where a compiled edge runs**: edge `j` of channel `l`, from its source (lane `U`, along `V`)
to its target (lane `U'`, along `V'`), on its track `T`, with first road `30 j` and the channel's
middle road `S = 30 (E - 1) + 10` (`E` edges). -/
theorem compiled_edge_regions (p : Program) (l j : ℕ) (hj : j < (p.srcs l).length) :
    ∃ T : ℤ, p.top l + 64 * j ≤ T ∧ T ≤ p.top l + 64 * j + 3 ∧
      laneOf (p.srcHead l j) + 74 ≤ T ∧ laneOf (p.tgtHead l j) + 100 ≤ T ∧
      alongOf (p.srcHead l j) + 174 + 4 * (30 * (j : ℤ) + (30 * ((p.srcs l).length - 1) + 10 : ℕ)
        + 30) ≤ alongOf (p.tgtHead l j) ∧
      (∀ q ∈ zoneList (p.edge l j) (p.srcHead l j),
          ∃ B ∈ edgeZoneBoxes (laneOf (p.srcHead l j)) (alongOf (p.srcHead l j)) T
            (laneOf (p.tgtHead l j)) (alongOf (p.tgtHead l j)) (30 * j)
            (30 * ((p.srcs l).length - 1) + 10), B.mem q) ∧
        (∀ e ∈ routePast [] (p.edge l j) (p.srcHead l j), ∀ z ∈ e.2.1,
          ∃ B ∈ edgeJunkBoxes (laneOf (p.srcHead l j)) (alongOf (p.srcHead l j)) T
            (laneOf (p.tgtHead l j)) (alongOf (p.tgtHead l j)) (30 * j)
            (30 * ((p.srcs l).length - 1) + 10), B.mem (e.1⁻¹.apply z)) ∧
        ∀ c ∈ routeCells (p.edge l j) (p.srcHead l j),
          (du c, dv c) ∈ edgeCellsUV (laneOf (p.srcHead l j)) (alongOf (p.srcHead l j)) T
            (laneOf (p.tgtHead l j)) (30 * j) (30 * ((p.srcs l).length - 1) + 10) := by
  obtain ⟨u, d, n, T, he, hT1, hT2, hu, hd, hn, hn30⟩ := p.edge_lengths l j hj
  have hs := (p.srcHead_parts l j).1
  rw [he]
  generalize p.srcHead l j = G at hs hu hn ⊢
  generalize p.tgtHead l j = G' at hd hn ⊢
  obtain ⟨r, x, y⟩ := G
  simp only at hs
  subst hs
  simp only [laneOf, alongOf] at hu hd hn ⊢
  push_cast at hn ⊢
  refine ⟨T, hT1, hT2, by omega, by omega, by omega, ?_⟩
  exact edge_regions rfl rfl (by omega) (by omega) (by push_cast; omega)

end Ant
