import Lpl.Route

/-!
# Composing routes: a checked route as one big gadget

`route_known` checks a whole route at once. To check a layout by its components, each component
(a node and the edge it leaves on, say) must be usable as one gadget inside a larger state:

**`route_known_ext`**: a route whose own check passes (`routeOK`, with its own unused cells `F`),
started on a known region `W` with extra cells `E` elsewhere, ends as its last head plus `F` and
`E`, known on `W` off its junk, provided every cell it visits (`RouteZone`) lies in `W` and avoids
`E`. Its visited cells are listed by `zoneList`, so that the condition can be computed.
-/

namespace Ant

/-- Every cell the route's models visit, placed along the route, satisfies `Q`. -/
def RouteZone (Q : Pos → Prop) : List Piece → Motion → Prop
  | [], _ => True
  | G :: Gs, h => (∀ q ∈ traj G.model G.time, Q ((h * G.start⁻¹).apply q)) ∧
      RouteZone Q Gs (h * G.start⁻¹ * G.out)

/-- The cells the route's models visit, placed along the route. -/
def zoneList : List Piece → Motion → List Pos
  | [], _ => []
  | G :: Gs, h => (traj G.model G.time).map (h * G.start⁻¹).apply ++
      zoneList Gs (h * G.start⁻¹ * G.out)

theorem routeZone_of_list {Q : Pos → Prop} (Gs : List Piece) (h : Motion)
    (hQ : ∀ p ∈ zoneList Gs h, Q p) : RouteZone Q Gs h := by
  induction Gs generalizing h with
  | nil => trivial
  | cons G Gs ih =>
    refine ⟨fun q hq => hQ _ (List.mem_append_left _ (List.mem_map_of_mem hq)), ih _ fun p hp => ?_⟩
    exact hQ p (List.mem_append_right _ hp)

theorem RouteZone.mono {Q Q' : Pos → Prop} (hQ : ∀ p, Q p → Q' p) :
    ∀ {Gs : List Piece} {h : Motion}, RouteZone Q Gs h → RouteZone Q' Gs h
  | [], _, _ => trivial
  | _ :: _, _, ⟨h1, h2⟩ => ⟨fun q hq => hQ _ (h1 q hq), RouteZone.mono hQ h2⟩

theorem routePast_boxed (Gs : List Piece) {P : Past} (hP : Boxed P) (h : Motion) :
    Boxed (routePast P Gs h) := by
  induction Gs generalizing P h with
  | nil => exact hP
  | cons G Gs ih =>
    refine ih (fun d hd => ?_) _
    rcases List.mem_cons.1 hd with rfl | hd
    · rfl
    · exact hP d hd

/-- **A checked route inside a larger state.** -/
theorem route_known_ext (Gs : List Piece) {P : Past} (hP : Boxed P) {F E : Finset Pos}
    {h : Motion} {s : State} {W : Pos → Prop} (hok : routeOK P F Gs h = true)
    (hz : RouteZone (fun p => W p ∧ p ∉ E) Gs h)
    (hs : Known (fun q => W q ∧ clear P q) ((seed.move h).addBlack (routeCells Gs h ∪ F ∪ E)) s) :
    Known (fun q => W q ∧ clear (routePast P Gs h) q)
      ((seed.move (routeEnd Gs h)).addBlack (F ∪ E)) (run (routeTime Gs) s) := by
  induction Gs generalizing P h s with
  | nil =>
    simpa [routeCells, routeEnd, routeTime, routePast, run] using hs
  | cons G Gs ih =>
    simp only [routeOK, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨⟨hv, hzc⟩, hrest⟩ := hok
    obtain ⟨hz1, hz2⟩ := hz
    rw [routeCells, Finset.union_assoc, Finset.union_assoc] at hs
    have h1 := Piece.step G hv h (E := routeCells Gs (h * G.start⁻¹ * G.out) ∪ (F ∪ E)) hs
      fun q hq => by
        have hq' := hzc q hq
        simp only [decide_eq_true_eq] at hq'
        refine ⟨⟨(hz1 q hq).1, fun d hd => ?_⟩, ?_⟩
        · have := hq'.1 d hd
          rw [hP d hd] at this
          exact not_mem_of_notInB this
        · have h2 := hq'.2
          simp only [Finset.mem_union, not_or] at h2 ⊢
          exact ⟨h2.1, h2.2, (hz1 q hq).2⟩
    have hP' : Boxed (((h * G.start⁻¹)⁻¹, G.junk, boxOf G.junk) :: P) := by
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · rfl
      · exact hP d hd
    rw [← Finset.union_assoc] at h1
    have h2 := ih hP' hrest hz2 (h1.mono fun q hq =>
        ⟨⟨hq.1, (List.forall_mem_cons.1 hq.2).2⟩, (List.forall_mem_cons.1 hq.2).1⟩)
    rw [routeTime, run_add]
    exact h2

end Ant
