import Lpl.Move

/-!
# Splitting the route check

The route check (`routeOK`) of a long route reduces to checks of its parts and to separations:

* **`routeOK_union`**: with more foreign cells `X`, the check passes exactly when it passes
  without them and every cell the route visits avoids `X`;
* **`routeOK_past_append`**: with more earlier junk `Q`, exactly when it passes without it and every
  visited cell is clear of `Q`;
* **`routeOK_append`**: a route `A ++ B` passes exactly when `A` passes with `B`'s cells as foreign
  cells and `B` passes with `A`'s junk as earlier junk, from where `A` ends.

So a component's check is its parts' checks (computed once, or proved in general) plus
statements that one part's visited cells avoid another part's cells or junk: separations.
-/

namespace Ant

theorem routeCells_append (A B : List Piece) (h : Motion) :
    routeCells (A ++ B) h = routeCells A h ∪ routeCells B (routeEnd A h) := by
  induction A generalizing h with
  | nil => simp [routeCells, routeEnd]
  | cons G A ih => simp only [List.cons_append, routeCells, routeEnd, ih, Finset.union_assoc]

theorem routeEnd_append (A B : List Piece) (h : Motion) :
    routeEnd (A ++ B) h = routeEnd B (routeEnd A h) := by
  induction A generalizing h with
  | nil => rfl
  | cons G A ih => exact ih _

theorem routePast_append (A B : List Piece) (P : Past) (h : Motion) :
    routePast P (A ++ B) h = routePast (routePast P A h) B (routeEnd A h) := by
  induction A generalizing P h with
  | nil => rfl
  | cons G A ih => exact ih _ _

theorem zoneList_append (A B : List Piece) (h : Motion) :
    zoneList (A ++ B) h = zoneList A h ++ zoneList B (routeEnd A h) := by
  induction A generalizing h with
  | nil => rfl
  | cons G A ih => simp only [List.cons_append, zoneList, routeEnd, ih, List.append_assoc]

/-- The route check, as a statement. -/
theorem routeOK_cons_iff (P : Past) (F : Finset Pos) (G : Piece) (Gs : List Piece) (h : Motion) :
    routeOK P F (G :: Gs) h = true ↔
      G.valid = true ∧
      (∀ q ∈ traj G.model G.time,
        (∀ d ∈ P, notInB d.2.1 d.2.2 (d.1.apply ((h * G.start⁻¹).apply q)) = true) ∧
        (h * G.start⁻¹).apply q ∉ routeCells Gs (h * G.start⁻¹ * G.out) ∪ F) ∧
      routeOK (((h * G.start⁻¹)⁻¹, G.junk, boxOf G.junk) :: P) F Gs (h * G.start⁻¹ * G.out) =
        true := by
  simp only [routeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  tauto

/-- **More foreign cells.** -/
theorem routeOK_union (P : Past) (F X : Finset Pos) :
    ∀ (Gs : List Piece) (h : Motion),
      routeOK P (F ∪ X) Gs h = true ↔
        routeOK P F Gs h = true ∧ ∀ q ∈ zoneList Gs h, q ∉ X := by
  intro Gs
  induction Gs generalizing P with
  | nil => intro h; simp [routeOK, zoneList]
  | cons G Gs ih =>
    intro h
    rw [routeOK_cons_iff, routeOK_cons_iff, ih]
    simp only [zoneList, List.mem_append, List.mem_map, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hv, hz, hr, hx⟩
      refine ⟨⟨hv, fun q hq => ⟨(hz q hq).1, ?_⟩, hr⟩, ?_⟩
      · exact ⟨(hz q hq).2.1, (hz q hq).2.2.1⟩
      · rintro q (⟨q', hq', rfl⟩ | hq)
        · exact (hz q' hq').2.2.2
        · exact hx q hq
    · rintro ⟨⟨hv, hz, hr⟩, hx⟩
      refine ⟨hv, fun q hq => ?_, hr, fun q hq => hx q (Or.inr hq)⟩
      have := (hz q hq).2
      exact ⟨(hz q hq).1, this.1, this.2, hx _ (Or.inl ⟨q, hq, rfl⟩)⟩

/-- **More earlier junk.** -/
theorem routeOK_past_append (F : Finset Pos) (Q : Past) :
    ∀ (Gs : List Piece) (P : Past) (h : Motion),
      routeOK (P ++ Q) F Gs h = true ↔
        routeOK P F Gs h = true ∧
          ∀ q ∈ zoneList Gs h, ∀ d ∈ Q, notInB d.2.1 d.2.2 (d.1.apply q) = true := by
  intro Gs
  induction Gs with
  | nil => intro P h; simp [routeOK, zoneList]
  | cons G Gs ih =>
    intro P h
    rw [routeOK_cons_iff, routeOK_cons_iff, ← List.cons_append, ih]
    simp only [zoneList, List.mem_append, List.mem_map, List.mem_append]
    constructor
    · rintro ⟨hv, hz, hr, hq⟩
      refine ⟨⟨hv, fun q hq' => ⟨fun d hd => (hz q hq').1 d (Or.inl hd), (hz q hq').2⟩, hr⟩, ?_⟩
      rintro q (⟨q', hq', rfl⟩ | hq'') d hd
      · exact (hz q' hq').1 d (Or.inr hd)
      · exact hq q hq'' d hd
    · rintro ⟨⟨hv, hz, hr⟩, hq⟩
      refine ⟨hv, fun q hq' => ⟨fun d hd => ?_, (hz q hq').2⟩, hr,
        fun q hq'' d hd => hq q (Or.inr hq'') d hd⟩
      rcases hd with hd | hd
      · exact (hz q hq').1 d hd
      · exact hq _ (Or.inl ⟨q, hq', rfl⟩) d hd

/-- **Splitting a route.** -/
theorem routeOK_append (P : Past) (F : Finset Pos) :
    ∀ (A B : List Piece) (h : Motion),
      routeOK P F (A ++ B) h = true ↔
        routeOK P (routeCells B (routeEnd A h) ∪ F) A h = true ∧
          routeOK (routePast P A h) F B (routeEnd A h) = true := by
  intro A
  induction A generalizing P with
  | nil => intro B h; simp [routeOK, routeEnd, routePast]
  | cons G A ih =>
    intro B h
    rw [List.cons_append, routeOK_cons_iff, routeOK_cons_iff, ih]
    simp only [routeEnd, routePast, routeCells_append, Finset.union_assoc]
    tauto

end Ant
