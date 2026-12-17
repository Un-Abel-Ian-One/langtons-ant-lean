import Lpl.BoxRoute

/-!
# Every edge passes its own route check

**`edge_routeOK`**: an edge (`s₀` periods, up `u`, `s` periods, down `d`, `n` periods) from any
head heading south-east passes its route check, for **every** choice of the five lengths: no
computation, standard axioms and the computed boxes of the two turns. Each piece's frame is
written in closed form (`SE_fwd`, `SE_gL`, …), its boxes are moved there, and the box conditions
(`BoxesOK`) are linear inequalities in the lengths.
-/

namespace Ant

/-- **The box conditions of every edge.** -/
theorem edge_boxesOK (t : Pos) (s₀ u s d n : ℕ) :
    BoxesOK (placed (edgePieces s₀ u s d n) ⟨3, t⟩) := by
  obtain ⟨x, y⟩ := t
  simp (config := {decide := true}) only [edgePieces, laneUp, laneDown, List.cons_append,
    List.nil_append, placed, Piece.start, inv_one, mul_one, Piece.out, SE_fwd, SE_gL, NE_fwd,
    NE_gR, SE_gR, SW_fwd, SW_gL, BoxesOK, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
    or_false, forall_eq, IsEmpty.forall_iff, implies_true, and_true, Piece.zoneBox,
    Piece.junkBox, Piece.cells, Finset.image_empty, Finset.image_singleton, Finset.mem_singleton,
    Finset.notMem_empty, DBox.move, DBox.rot, turnLZone, turnLJunk, turnRZone, turnRJunk,
    DBox.Apart, DBox.mem, du, dv, Motion.apply, rotate_two, rotate_three, rotate_zero, cellL,
    cellR, Prod.mk_add_mk, ↓reduceIte, true_and]
  and_intros <;> omega

/-- **Every edge passes its own route check.** -/
theorem edge_routeOK (t : Pos) (s₀ u s d n : ℕ) :
    routeOK [] ∅ (edgePieces s₀ u s d n) ⟨3, t⟩ = true :=
  routeOK_of_boxes _ _ _ _
    (by simp [edgePieces, laneUp, laneDown, Piece.valid]) (edge_boxesOK t s₀ u s d n)
    (by simp) (by simp)

end Ant
