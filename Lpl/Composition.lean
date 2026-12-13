import Lpl.ProofTag

/-!
# Composition in G: a route's element is the product of its pieces

A route is a list of gadgets: straight stretches and turns (`stairGadgets`). Its element of G
is their ordered product (`pathElt`).

* **`gadgetsElt_eq_prod`**, **`gadgetsElt_append`**: the element of a list of gadgets is the
  product of their elements, so concatenating pieces multiplies their elements, in order.
* **`straight_add`**: consecutive straight stretches merge, so where a split falls inside a
  straight stretch does not matter.
* **`stairElt_append`**, **`finalHead_append`**: splitting a route `ds ++ ds'` into two pieces
  factors its element: the first piece's element times the second piece's, where the second
  piece starts in the direction the first one ends in (`dirAfter`).
* **`pi_straight`**, **`pi_stairElt_length`**: in G′ every straight stretch vanishes, so a
  piece's image in G′ depends only on its starting direction and its number of turns, not on
  its distances. **`pi_finalHead_append`**: so in G′ a component contributes a factor that is
  independent of its context, and the whole route's image is the product of these factors.

In G the pieces' elements do depend on their distances, which is why G tells all 78 resolution
proof types apart while G′ sees only 3.

Standard axioms only.
-/

namespace Ant

/-! ## Gadget lists -/

/-- The element of a list of gadgets. -/
def gadgetsElt (p : List Gadget) : Motion := pathElt 1 p

theorem pathElt_mul (g : Motion) : ∀ p : List Gadget, pathElt g p = g * pathElt 1 p
  | [] => by simp [pathElt]
  | x :: p => by
    rw [pathElt, pathElt, pathElt_mul (g * x.elt) p, pathElt_mul (1 * x.elt) p, one_mul,
      mul_assoc]

theorem gadgetsElt_cons (x : Gadget) (p : List Gadget) :
    gadgetsElt (x :: p) = x.elt * gadgetsElt p := by
  rw [gadgetsElt, pathElt, pathElt_mul, one_mul]; rfl

/-- **A route's element is the ordered product of its gadgets' elements.** -/
theorem gadgetsElt_eq_prod : ∀ p : List Gadget, gadgetsElt p = (p.map Gadget.elt).prod
  | [] => rfl
  | x :: p => by rw [gadgetsElt_cons, gadgetsElt_eq_prod p, List.map_cons, List.prod_cons]

/-- **Concatenating pieces multiplies their elements.** -/
theorem gadgetsElt_append (p q : List Gadget) :
    gadgetsElt (p ++ q) = gadgetsElt p * gadgetsElt q := by
  rw [gadgetsElt_eq_prod, gadgetsElt_eq_prod, gadgetsElt_eq_prod, List.map_append,
    List.prod_append]

/-- **Consecutive straight stretches merge.** -/
theorem straight_add (a b : ℕ) :
    (Gadget.straight (a + b)).elt = (Gadget.straight a).elt * (Gadget.straight b).elt := by
  refine Motion.ext (by simp [Gadget.elt, mul_def]) ?_
  simp only [Gadget.elt, mul_def, rotate_zero]
  rw [add_nsmul]

/-! ## Routes -/

/-- The direction after a route of distances `ds`, starting in direction `sw`. -/
def dirAfter (sw : Bool) (ds : List ℕ) : Bool := if ds.length % 2 = 0 then sw else !sw

/-- The element of a route, starting in direction `sw`. -/
def stairElt (sw : Bool) (ds : List ℕ) : Motion := gadgetsElt (stairGadgets sw ds)

theorem stairGadgets_append : ∀ (sw : Bool) (ds ds' : List ℕ),
    stairGadgets sw (ds ++ ds') = stairGadgets sw ds ++ stairGadgets (dirAfter sw ds) ds'
  | sw, [], ds' => by simp [stairGadgets, dirAfter]
  | true, d :: ds, ds' => by
    rw [List.cons_append, stairGadgets, stairGadgets, stairGadgets_append false ds ds',
      List.cons_append, List.cons_append]
    congr 3
    simp only [dirAfter, List.length_cons]
    by_cases h : ds.length % 2 = 0
    · simp [h, show ¬ ((ds.length + 1) % 2 = 0) by omega]
    · simp [h, show (ds.length + 1) % 2 = 0 by omega]
  | false, d :: ds, ds' => by
    rw [List.cons_append, stairGadgets, stairGadgets, stairGadgets_append true ds ds',
      List.cons_append, List.cons_append]
    congr 3
    simp only [dirAfter, List.length_cons]
    by_cases h : ds.length % 2 = 0
    · simp [h, show ¬ ((ds.length + 1) % 2 = 0) by omega]
    · simp [h, show (ds.length + 1) % 2 = 0 by omega]

/-- **Splitting a route factors its element**, with the direction handed on. -/
theorem stairElt_append (sw : Bool) (ds ds' : List ℕ) :
    stairElt sw (ds ++ ds') = stairElt sw ds * stairElt (dirAfter sw ds) ds' := by
  rw [stairElt, stairGadgets_append, gadgetsElt_append]; rfl

theorem head_true_zero' : head true 0 = 1 := rfl

/-- The final head is the element of the whole route. -/
theorem finalHead_eq (ds : List ℕ) : finalHead ds = stairElt true ds := by
  rw [finalHead, ← pathElt_stair, head_true_zero']; rfl

/-- **The final head of a route split in two** is the product of the two pieces' elements. -/
theorem finalHead_append (ds ds' : List ℕ) :
    finalHead (ds ++ ds') = finalHead ds * stairElt (dirAfter true ds) ds' := by
  rw [finalHead_eq, finalHead_eq, stairElt_append]

/-! ## In G′ the pieces are independent of their context -/

/-- **Straight stretches vanish in G′.** -/
theorem pi_straight (k : ℕ) : π (Gadget.straight k).elt = 1 := by
  rw [show (1 : G') = π 1 from rfl, pi_eq_iff]
  refine ⟨rfl, ?_⟩
  simp only [Gadget.elt, lam, seedShift, one_def, Prod.smul_mk, nsmul_eq_mul, Prod.fst_sub,
    Prod.snd_sub]
  constructor <;> exact ⟨(k : ℤ), by simp; ring⟩

theorem stairElt_cons_true (d : ℕ) (ds : List ℕ) :
    stairElt true (d :: ds) = (Gadget.straight d).elt * gL * stairElt false ds := by
  rw [stairElt, stairGadgets, gadgetsElt_cons, gadgetsElt_cons, ← mul_assoc]; rfl

theorem stairElt_cons_false (d : ℕ) (ds : List ℕ) :
    stairElt false (d :: ds) = (Gadget.straight d).elt * gR * stairElt true ds := by
  rw [stairElt, stairGadgets, gadgetsElt_cons, gadgetsElt_cons, ← mul_assoc]; rfl

/-- **In G′ a piece depends only on its starting direction and number of turns.** -/
theorem pi_stairElt_length : ∀ (sw : Bool) (ds ds' : List ℕ), ds.length = ds'.length →
    π (stairElt sw ds) = π (stairElt sw ds')
  | _, [], [], _ => rfl
  | true, d :: ds, d' :: ds', h => by
    rw [stairElt_cons_true, stairElt_cons_true, map_mul, map_mul, map_mul, map_mul, pi_straight,
      pi_straight, pi_stairElt_length false ds ds' (by simpa using h)]
  | false, d :: ds, d' :: ds', h => by
    rw [stairElt_cons_false, stairElt_cons_false, map_mul, map_mul, map_mul, map_mul,
      pi_straight, pi_straight, pi_stairElt_length true ds ds' (by simpa using h)]

/-- The context-free G′ factor of a piece with `n` turns, starting in direction `sw`. -/
def pieceTag (sw : Bool) (n : ℕ) : G' := π (stairElt sw (List.replicate n 0))

theorem pi_stairElt (sw : Bool) (ds : List ℕ) : π (stairElt sw ds) = pieceTag sw ds.length :=
  pi_stairElt_length sw ds _ (by simp)

/-- **Composition in G′**: the image of a route split in two is the product of two factors,
each depending only on its piece's starting direction and number of turns. -/
theorem pi_finalHead_append (ds ds' : List ℕ) :
    π (finalHead (ds ++ ds')) =
      pieceTag true ds.length * pieceTag (dirAfter true ds) ds'.length := by
  rw [finalHead_append, map_mul, finalHead_eq, pi_stairElt, pi_stairElt]

end Ant
