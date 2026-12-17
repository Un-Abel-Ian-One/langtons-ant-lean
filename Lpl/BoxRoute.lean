import Lpl.RouteSplit
import Lpl.PieceBoxes

/-!
# Route checks from boxes

**`routeOK_of_boxes`**: a route whose pieces' visited cells and junk lie in boxes (in lane and
along) passes its route check, with no computation, if every later piece's visited box is
disjoint from every earlier piece's junk box, and every later piece's layout cells lie outside
every earlier piece's visited box (and outside the foreign cells' reach).

The boxes of a placed piece are its model boxes moved by its frame (`pieceZone`, `pieceJunk`):
`zoneBox`, `junkBox` give them for every piece (`piece_in_boxes`), from the computed facts for
turns and merges and the general road boxes.
-/

namespace Ant

/-- Two boxes are apart: one coordinate separates them. -/
def DBox.Apart (a b : DBox) : Prop := a.u1 < b.u0 ∨ b.u1 < a.u0 ∨ a.v1 < b.v0 ∨ b.v1 < a.v0

theorem DBox.not_mem_of_apart {a b : DBox} (h : a.Apart b) {p : Pos} (ha : a.mem p) :
    ¬ b.mem p := by
  intro hb
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  rcases h with h | h | h | h <;> omega

namespace Piece

/-- The box of the cells a piece's model visits (in its frame). -/
def zoneBox : Piece → DBox
  | road k => ⟨-4 * (k : ℤ) - 6, 0, -3, 7⟩
  | turnL => turnLZone
  | turnR => turnRZone
  | merge k _ => mergeZone k

/-- The box of a piece's junk (in its frame). -/
def junkBox : Piece → DBox
  | road k => ⟨-4 * (k : ℤ) + 1, 0, -3, 7⟩
  | turnL => turnLJunk
  | turnR => turnRJunk
  | merge k _ => mergeJunk k

/-- **Every valid piece's cells and junk lie in its boxes.** -/
theorem in_boxes (G : Piece) (hG : G.valid = true) :
    (∀ q ∈ traj G.model G.time, G.zoneBox.mem q) ∧ ∀ q ∈ G.junk, G.junkBox.mem q := by
  cases G with
  | road k => exact ⟨road_zone_box k, road_junk_box k⟩
  | turnL => exact turnL_boxes
  | turnR => exact turnR_boxes
  | merge k T =>
    have := merge_boxes (k, T) (by simpa [valid] using hG)
    exact this

end Piece

/-- A placed piece: its visited box, its junk box (both placed) and its layout cells. -/
structure Placed where
  zone : DBox
  junk : DBox
  cells : Finset Pos

/-- The placed pieces of a route from the head `h`. -/
def placed : List Piece → Motion → List Placed
  | [], _ => []
  | G :: Gs, h =>
    ⟨G.zoneBox.move (h * G.start⁻¹), G.junkBox.move (h * G.start⁻¹),
      G.cells.image (h * G.start⁻¹).apply⟩ :: placed Gs (h * G.start⁻¹ * G.out)

/-- Every later piece's visited box is apart from every earlier piece's junk box, and every later
piece's cells lie outside every earlier piece's visited box. -/
def BoxesOK : List Placed → Prop
  | [] => True
  | b :: bs => (∀ b' ∈ bs, b'.zone.Apart b.junk) ∧ (∀ b' ∈ bs, ∀ c ∈ b'.cells, ¬ b.zone.mem c) ∧
      BoxesOK bs

theorem routeCells_placed : ∀ (Gs : List Piece) (h : Motion) (c : Pos),
    c ∈ routeCells Gs h → ∃ b ∈ placed Gs h, c ∈ b.cells
  | [], _, c, hc => by simp [routeCells] at hc
  | G :: Gs, h, c, hc => by
    simp only [routeCells, Finset.mem_union] at hc
    rcases hc with hc | hc
    · exact ⟨_, List.mem_cons_self, hc⟩
    · obtain ⟨b, hb, hcb⟩ := routeCells_placed Gs _ c hc
      exact ⟨b, List.mem_cons_of_mem _ hb, hcb⟩

/-- **A route check from boxes.** Earlier junk `P` must be apart from every visited box, and the
foreign cells `F` outside every visited box. -/
theorem routeOK_of_boxes : ∀ (Gs : List Piece) (h : Motion) (P : Past) (F : Finset Pos),
    (∀ G ∈ Gs, G.valid = true) → BoxesOK (placed Gs h) →
    (∀ d ∈ P, d.2.2 = boxOf d.2.1 ∧ ∃ jb : DBox, (∀ x ∈ d.2.1, jb.mem (d.1⁻¹.apply x)) ∧
      ∀ b ∈ placed Gs h, b.zone.Apart jb) →
    (∀ c ∈ F, ∀ b ∈ placed Gs h, ¬ b.zone.mem c) →
    routeOK P F Gs h = true
  | [], _, _, _, _, _, _, _ => rfl
  | G :: Gs, h, P, F, hv, hb, hP, hF => by
    obtain ⟨hJ, hC, hrest⟩ := hb
    obtain ⟨hz, hj⟩ := G.in_boxes (hv G List.mem_cons_self)
    rw [routeOK_cons_iff]
    refine ⟨hv G List.mem_cons_self, fun q hq => ⟨fun d hd => ?_, ?_⟩, ?_⟩
    · -- earlier junk
      have hpz := DBox.mem_move (hz q hq) (h * G.start⁻¹)
      obtain ⟨hbox, jb, hjb, happ⟩ := hP d hd
      rw [hbox]
      simp only [notInB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      refine Or.inr fun hmem => ?_
      have := hjb _ hmem
      rw [Motion.apply_inv_left] at this
      exact DBox.not_mem_of_apart (happ _ List.mem_cons_self) hpz this
    · -- later cells and foreign cells
      have hpz := DBox.mem_move (hz q hq) (h * G.start⁻¹)
      rw [Finset.mem_union, not_or]
      refine ⟨fun hc => ?_, fun hc => hF _ hc _ List.mem_cons_self hpz⟩
      obtain ⟨b, hb', hcb⟩ := routeCells_placed Gs _ _ hc
      exact hC b hb' _ hcb hpz
    · refine routeOK_of_boxes Gs _ _ F (fun G' hG' => hv G' (List.mem_cons_of_mem _ hG')) hrest
        ?_ (fun c hc b hb => hF c hc b (List.mem_cons_of_mem _ hb))
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · refine ⟨rfl, G.junkBox.move (h * G.start⁻¹), fun x hx => ?_, fun b hb => hJ b hb⟩
        rw [inv_inv]
        exact DBox.mem_move (hj x hx) _
      · obtain ⟨hbox, jb, hjb, happ⟩ := hP d hd
        exact ⟨hbox, jb, hjb, fun b hb => happ b (List.mem_cons_of_mem _ hb)⟩

end Ant
