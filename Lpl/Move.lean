import Lpl.Compose

/-!
# Routes move with G

Every piece is placed relative to the head before it, so moving a whole route by a rigid motion
`τ` moves everything with it: its layout cells (`routeCells_move`), its last head
(`routeEnd_move`), the cells its models visit (`zoneList_move`), and its junk (`routePast_move`:
the frames change, the junk sets in them do not). **`routeOK_move`**: the route check gives the
same answer for the moved route, with the earlier junk and the foreign cells moved too. So a
component that is checked once, in a model frame, is checked wherever it is placed.
-/

namespace Ant

/-- Earlier junk, moved by `τ`. -/
def shiftPast (τ : Motion) (P : Past) : Past := P.map fun d => (d.1 * τ⁻¹, d.2)

theorem routeEnd_move (τ : Motion) : ∀ (Gs : List Piece) (h : Motion),
    routeEnd Gs (τ * h) = τ * routeEnd Gs h
  | [], _ => rfl
  | G :: Gs, h => by
    simp only [routeEnd]
    rw [← routeEnd_move τ Gs (h * G.start⁻¹ * G.out)]
    simp only [mul_assoc]

theorem routeCells_move (τ : Motion) : ∀ (Gs : List Piece) (h : Motion),
    routeCells Gs (τ * h) = (routeCells Gs h).image τ.apply
  | [], _ => by simp [routeCells]
  | G :: Gs, h => by
    simp only [routeCells, Finset.image_union, Finset.image_image]
    rw [show τ * h * G.start⁻¹ * G.out = τ * (h * G.start⁻¹ * G.out) by simp only [mul_assoc],
      routeCells_move τ Gs]
    congr 1
    congr 1
    funext q
    simp only [Function.comp, mul_assoc, Motion.apply_mul]

theorem zoneList_move (τ : Motion) : ∀ (Gs : List Piece) (h : Motion),
    zoneList Gs (τ * h) = (zoneList Gs h).map τ.apply
  | [], _ => rfl
  | G :: Gs, h => by
    simp only [zoneList, List.map_append, List.map_map]
    rw [show τ * h * G.start⁻¹ * G.out = τ * (h * G.start⁻¹ * G.out) by simp only [mul_assoc],
      zoneList_move τ Gs]
    congr 1
    congr 1
    funext q
    simp only [Function.comp, mul_assoc, Motion.apply_mul]

theorem routePast_move (τ : Motion) : ∀ (Gs : List Piece) (P : Past) (h : Motion),
    routePast (shiftPast τ P) Gs (τ * h) = shiftPast τ (routePast P Gs h)
  | [], _, _ => rfl
  | G :: Gs, P, h => by
    simp only [routePast]
    rw [show τ * h * G.start⁻¹ * G.out = τ * (h * G.start⁻¹ * G.out) by simp only [mul_assoc]]
    rw [← routePast_move τ Gs]
    congr 1
    simp only [shiftPast, List.map_cons, mul_inv_rev, mul_assoc]

theorem shiftPast_apply (τ : Motion) (d : Motion × Finset Pos × Box) (q : Pos) :
    (d.1 * τ⁻¹).apply (τ.apply q) = d.1.apply q := by
  rw [Motion.apply_mul, Motion.apply_inv_left]

/-- **The route check is unchanged when everything moves together.** -/
theorem routeOK_move (τ : Motion) : ∀ (Gs : List Piece) (P : Past) (F : Finset Pos) (h : Motion),
    routeOK (shiftPast τ P) (F.image τ.apply) Gs (τ * h) = routeOK P F Gs h
  | [], _, _, _ => rfl
  | G :: Gs, P, F, h => by
    simp only [routeOK]
    rw [show τ * h * G.start⁻¹ * G.out = τ * (h * G.start⁻¹ * G.out) by simp only [mul_assoc],
      show τ * h * G.start⁻¹ = τ * (h * G.start⁻¹) by simp only [mul_assoc]]
    have hrest : routeOK (((τ * (h * G.start⁻¹))⁻¹, G.junk, boxOf G.junk) :: shiftPast τ P)
        (F.image τ.apply) Gs (τ * (h * G.start⁻¹ * G.out)) =
        routeOK (((h * G.start⁻¹)⁻¹, G.junk, boxOf G.junk) :: P) F Gs
          (h * G.start⁻¹ * G.out) := by
      rw [← routeOK_move τ Gs _ F]
      congr 2
      simp only [mul_inv_rev]
    rw [hrest]
    have hinj := Motion.apply_injective τ
    have hE : routeCells Gs (τ * (h * G.start⁻¹ * G.out)) ∪ F.image τ.apply =
        (routeCells Gs (h * G.start⁻¹ * G.out) ∪ F).image τ.apply := by
      rw [routeCells_move, Finset.image_union]
    simp only [hE, shiftPast, List.all_map, Function.comp_def, Motion.apply_mul,
      Motion.apply_inv_left, hinj.mem_finset_image]

end Ant
