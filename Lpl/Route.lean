import Lpl.Switch
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Routes: chains of gadgets checked by one computation

A **route** is a list of elementary gadgets (`Piece`s): a straight road of `k` periods, the left
and right turns, and the conveyor merge entered on one of its roads. Each gadget is placed where
the head before it stands; its layout cells are the turn cell, or the merge's trail.

**`route_known`**: if the Boolean check `routeOK` passes, a state that starts as the route's first
head plus the route's cells and some foreign cells `F` becomes, after the route's total time,
the route's last head plus `F`, known everywhere except on the junk the gadgets left behind. The
check asks, gadget by gadget, that every cell the gadget's model visits avoids the junk of all
earlier gadgets and the layout cells still to come. **`route_strip`**, **`route_highway`**: if
moreover no junk and no foreign cell lies on the last head's road, the ant is that head on its
whole road and runs away on a highway.

No new finite facts: each gadget lands by the facts already proved for it (`fwd_lands`,
`modelL_head`, `modelR_head`, `merge_lands`). Junk is compared through a bounding box (computed
with `Finset.sup`, so it needs no checking): most visited cells lie outside the box of most
earlier junk, and only cells inside it are looked up.
-/

namespace Ant

/-! ## Pieces -/

/-- The elementary gadgets. `merge k T` is road `k` of the conveyor, which takes `T` steps. -/
inductive Piece where
  | road (k : ℕ)
  | turnL
  | turnR
  | merge (k T : ℕ)
  deriving DecidableEq, Repr

namespace Piece

/-- Where the gadget's model has its head, in the gadget's frame. -/
def start : Piece → Motion
  | merge k _ => mergeEntry k
  | _ => 1

/-- The gadget's own layout cells, in its frame. -/
def cells : Piece → Finset Pos
  | road _ => ∅
  | turnL => {cellL}
  | turnR => {cellR}
  | merge _ _ => trail

/-- How many steps the gadget takes. -/
def time : Piece → ℕ
  | road k => k * 104
  | turnL => 2599
  | turnR => 7811
  | merge _ T => T

/-- The head it leaves as, in its frame. -/
def out : Piece → Motion
  | road k => fwd k
  | turnL => gL
  | turnR => gR
  | merge _ _ => mergeExit

/-- The model: its head and its cells. -/
def model (G : Piece) : State := (seed.move G.start).addBlack G.cells

/-- A merge must be on one of the conveyor's checked roads. -/
def valid : Piece → Bool
  | merge k T => decide ((k, T) ∈ mergeRoads)
  | _ => true

/-- What the gadget leaves behind, in its frame: where its model ends up differing from the
clean head. -/
def junk (G : Piece) : Finset Pos := debris (seed.move G.out) (run G.time G.model)

/-- **Every valid gadget lands on its head**, by the facts already proved for it. -/
theorem lands (G : Piece) (hG : G.valid = true) :
    (run G.time G.model).pos = (seed.move G.out).pos ∧
      (run G.time G.model).heading = (seed.move G.out).heading := by
  cases G with
  | road k =>
    have e : (road k).model = seed := by
      simp only [model, start, cells, State.move_one, State.addBlack_empty]
    rw [e]; exact fwd_lands k
  | turnL =>
    have e : turnL.model = seed.addBlack {cellL} := by
      simp only [model, start, cells, State.move_one]
    rw [e]; refine ⟨?_, modelL_head.heading⟩
    change (run 2599 _).pos = (seed.move gL).pos
    rw [modelL_head.pos, add_zero]
  | turnR =>
    have e : turnR.model = seed.addBlack {cellR} := by
      simp only [model, start, cells, State.move_one]
    rw [e]; refine ⟨?_, modelR_head.heading⟩
    change (run 7811 _).pos = (seed.move gR).pos
    rw [modelR_head.pos, add_zero]
  | merge k T =>
    have h := merge_lands (k, T) (by simpa [valid] using hG)
    exact ⟨h.1, h.2.1⟩

/-- **A gadget placed at the head `h`.** Its frame is `h * G.start⁻¹`. -/
theorem step (G : Piece) (hG : G.valid = true) (h : Motion) {W : Pos → Prop}
    {E : Finset Pos} {s : State}
    (hs : Known W ((seed.move h).addBlack (G.cells.image (h * G.start⁻¹).apply ∪ E)) s)
    (hz : ∀ q ∈ traj G.model G.time,
      W ((h * G.start⁻¹).apply q) ∧ (h * G.start⁻¹).apply q ∉ E) :
    Known (fun q => W q ∧ (h * G.start⁻¹)⁻¹.apply q ∉ G.junk)
      ((seed.move (h * G.start⁻¹ * G.out)).addBlack E) (run G.time s) := by
  have hm : (seed.move h).addBlack (G.cells.image (h * G.start⁻¹).apply ∪ E) =
      (G.model.move (h * G.start⁻¹)).addBlack E := by
    rw [model, State.addBlack_move, ← State.move_mul, mul_assoc, inv_mul_cancel, mul_one,
      addBlack_addBlack]
  rw [hm] at hs
  exact Known.local_at (h * G.start⁻¹) hs (fun q hq => hz q (List.mem_toFinset.1 hq))
    (G.lands hG).1 (G.lands hG).2

end Piece

/-! ## Bounding boxes -/

/-- A box: upper bounds of `x`, `-x`, `y`, `-y`. -/
abbrev Box := WithBot ℤ × WithBot ℤ × WithBot ℤ × WithBot ℤ

/-- The bounding box of a finite set of cells. -/
def boxOf (D : Finset Pos) : Box :=
  (D.sup fun p => (p.1 : WithBot ℤ), D.sup fun p => ((-p.1 : ℤ) : WithBot ℤ),
    D.sup fun p => (p.2 : WithBot ℤ), D.sup fun p => ((-p.2 : ℤ) : WithBot ℤ))

/-- Being inside a box. -/
def inBox (b : Box) (p : Pos) : Bool :=
  decide ((p.1 : WithBot ℤ) ≤ b.1) && decide (((-p.1 : ℤ) : WithBot ℤ) ≤ b.2.1) &&
    decide ((p.2 : WithBot ℤ) ≤ b.2.2.1) && decide (((-p.2 : ℤ) : WithBot ℤ) ≤ b.2.2.2)

theorem inBox_of_mem {D : Finset Pos} {p : Pos} (h : p ∈ D) : inBox (boxOf D) p = true := by
  simp only [inBox, boxOf, Bool.and_eq_true]
  exact ⟨⟨⟨decide_eq_true (Finset.le_sup (f := fun p : Pos => (p.1 : WithBot ℤ)) h),
    decide_eq_true (Finset.le_sup (f := fun p : Pos => ((-p.1 : ℤ) : WithBot ℤ)) h)⟩,
    decide_eq_true (Finset.le_sup (f := fun p : Pos => (p.2 : WithBot ℤ)) h)⟩,
    decide_eq_true (Finset.le_sup (f := fun p : Pos => ((-p.2 : ℤ) : WithBot ℤ)) h)⟩

/-- `p ∉ D`, looked up only inside `D`'s box. -/
def notInB (D : Finset Pos) (b : Box) (p : Pos) : Bool := !inBox b p || decide (p ∉ D)

theorem not_mem_of_notInB {D : Finset Pos} {p : Pos} (h : notInB D (boxOf D) p = true) :
    p ∉ D := by
  intro hp
  simp only [notInB, inBox_of_mem hp, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact h hp

/-! ## Routes -/

/-- The layout cells of a route starting at the head `h`. -/
def routeCells : List Piece → Motion → Finset Pos
  | [], _ => ∅
  | G :: Gs, h => G.cells.image (h * G.start⁻¹).apply ∪ routeCells Gs (h * G.start⁻¹ * G.out)

/-- The head a route ends as. -/
def routeEnd : List Piece → Motion → Motion
  | [], h => h
  | G :: Gs, h => routeEnd Gs (h * G.start⁻¹ * G.out)

/-- How long a route takes. -/
def routeTime : List Piece → ℕ
  | [] => 0
  | G :: Gs => routeTime Gs + G.time

/-- Junk left so far: for each gadget, the inverse of its frame, its junk and the junk's box. -/
abbrev Past := List (Motion × Finset Pos × Box)

/-- Off all junk so far. -/
def clear (P : Past) (q : Pos) : Prop := ∀ d ∈ P, d.1.apply q ∉ d.2.1

/-- The junk after a route. -/
def routePast : Past → List Piece → Motion → Past
  | P, [], _ => P
  | P, G :: Gs, h => routePast (((h * G.start⁻¹)⁻¹, G.junk, boxOf G.junk) :: P) Gs
      (h * G.start⁻¹ * G.out)

/-- **The route check**: gadget by gadget, every cell the model visits (placed in the gadget's
frame) avoids all earlier junk and the layout cells still to come (`F`: foreign cells). -/
def routeOK (P : Past) (F : Finset Pos) : List Piece → Motion → Bool
  | [], _ => true
  | G :: Gs, h =>
    let g := h * G.start⁻¹
    let E := routeCells Gs (g * G.out) ∪ F
    let J := G.junk
    G.valid &&
      (traj G.model G.time).all (fun q =>
        let p := g.apply q
        P.all (fun d => notInB d.2.1 d.2.2 (d.1.apply p)) && decide (p ∉ E)) &&
      routeOK ((g⁻¹, J, boxOf J) :: P) F Gs (g * G.out)

/-- Every box in the junk list is its set's box. -/
def Boxed (P : Past) : Prop := ∀ d ∈ P, d.2.2 = boxOf d.2.1

/-- **Routes are correct when the check passes.** -/
theorem route_known (Gs : List Piece) {P : Past} (hP : Boxed P) {F : Finset Pos} {h : Motion}
    {s : State} (hok : routeOK P F Gs h = true)
    (hs : Known (clear P) ((seed.move h).addBlack (routeCells Gs h ∪ F)) s) :
    Known (clear (routePast P Gs h)) ((seed.move (routeEnd Gs h)).addBlack F)
      (run (routeTime Gs) s) := by
  induction Gs generalizing P h s with
  | nil =>
    simpa [routeCells, routeEnd, routeTime, routePast, run] using hs
  | cons G Gs ih =>
    simp only [routeOK, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨⟨hv, hz⟩, hrest⟩ := hok
    rw [routeCells, Finset.union_assoc] at hs
    have h1 := Piece.step G hv h hs fun q hq => by
      have hq' := hz q hq
      simp only [decide_eq_true_eq] at hq'
      refine ⟨fun d hd => ?_, hq'.2⟩
      have := hq'.1 d hd
      rw [hP d hd] at this
      exact not_mem_of_notInB this
    have hP' : Boxed (((h * G.start⁻¹)⁻¹, G.junk, boxOf G.junk) :: P) := by
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · rfl
      · exact hP d hd
    have h2 := ih hP' hrest (h1.mono fun q hq => by
      refine ⟨(List.forall_mem_cons.1 hq).2, ?_⟩
      exact (List.forall_mem_cons.1 hq).1)
    rw [routeTime, run_add]
    exact h2

/-! ## The last head's road -/

/-- The road of the head at `h`: the cells a fresh highway from there can use. -/
def onRoad (h : Motion) (q : Pos) : Prop :=
  0 ≤ aC (h⁻¹.apply q) ∧ -6 ≤ bC (h⁻¹.apply q) ∧ bC (h⁻¹.apply q) ≤ 14

instance (h : Motion) : DecidablePred (onRoad h) := fun q => by unfold onRoad; infer_instance

theorem onRoad_road (h : Motion) (n : ℕ) : onRoad h (h.apply (run n seed).pos) := by
  unfold onRoad
  rw [Motion.apply_inv_left]
  exact ⟨seed_road_aC n, seed_road_bC n⟩

/-- **The end check**: no junk and no foreign cell on the last head's road. -/
def endOK (P : Past) (F : Finset Pos) (h : Motion) : Bool :=
  P.all (fun d => decide (∀ x ∈ d.2.1, ¬ onRoad h (d.1⁻¹.apply x))) &&
    decide (∀ c ∈ F, ¬ onRoad h c)

/-- **The route ends as a fresh head on its whole road.** -/
theorem route_strip {P : Past} {F : Finset Pos} {h : Motion} {s : State}
    (hs : Known (clear P) ((seed.move h).addBlack F) s) (hend : endOK P F h = true) :
    Known (onRoad h) (seed.move h) s := by
  simp only [endOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hend
  obtain ⟨h1, h2⟩ := hend
  refine ⟨hs.pos, hs.heading, fun q hq => ?_⟩
  have hc : clear P q := by
    intro d hd hm
    have := h1 d hd _ hm
    rw [Motion.apply_inv_left] at this
    exact this hq
  have e := hs.agree q hc
  rw [add_zero] at e ⊢
  rw [e, color_addBlack]
  simp [show q ∉ F from fun hF => h2 q hF hq]

/-- **And it runs away on a highway.** -/
theorem route_highway {P : Past} {F : Finset Pos} {h : Motion} {s : State}
    (hs : Known (clear P) ((seed.move h).addBlack F) s) (hend : endOK P F h = true) :
    IsHighway s 0 104 := by
  have hk := route_strip hs hend
  have hk' : Known (onRoad h) ((seed.move h).addBlack ∅) s := by
    rw [State.addBlack_empty]; exact hk
  exact Known.highway hk' (fun _ => Finset.notMem_empty _) (onRoad_road h)

end Ant
