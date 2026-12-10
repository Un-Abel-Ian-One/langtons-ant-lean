import Lpl.PathThm

/-!
# Staircases: the geometry that keeps a path from tripping over its own past

A **staircase** alternates south-west and south-east legs: a south-west head turns left
(to south-east), a south-east head turns right (to south-west). Measure each cell by

* `aC q = ⟨q, (-2, -2)⟩`: how far along south-west;
* `bC q = ⟨q, (2, -2)⟩`: how far along south-east.

South-west legs increase `aC` and keep `bC`; south-east legs do the opposite. The junk a path
leaves behind satisfies a simple invariant (`OwnSW`, `OwnSE`), preserved by every move and
keeping the junk off every future road. So only cells *not* belonging to the path's own past
(the layout's switch cells) need checking: `stair_correct`.
-/

set_option linter.style.native false

namespace Ant

/-! ## Coordinates -/

def aC (q : Pos) : ℤ := dot q seedShift
def bC (q : Pos) : ℤ := dot q shiftSE

theorem aC_add (p q : Pos) : aC (p + q) = aC p + aC q := dot_add _ _ _
theorem bC_add (p q : Pos) : bC (p + q) = bC p + bC q := dot_add _ _ _

theorem rotate_three (q : Pos) : rotate 3 q = (-q.2, q.1) := by
  simp [rotate, show cs 3 = 0 by decide, show sn 3 = -1 by decide]

theorem aC_rot3 (q : Pos) : aC (rotate 3 q) = -bC q := by
  rw [rotate_three]; simp [aC, bC, dot, seedShift, shiftSE]

theorem bC_rot3 (q : Pos) : bC (rotate 3 q) = aC q := by
  rw [rotate_three]; simp [aC, bC, dot, seedShift, shiftSE]; ring

theorem aC_nsmul (k : ℕ) : aC (k • seedShift) = 8 * k := by
  rw [aC, dot_nsmul, show dot seedShift seedShift = 8 by decide]; ring

theorem bC_nsmul (k : ℕ) : bC (k • seedShift) = 0 := by
  rw [bC, dot_nsmul, show dot seedShift shiftSE = 0 by decide, mul_zero]

/-! ## Heads facing south-west (`⟨0, p⟩`) and south-east (`⟨3, p⟩`) -/

theorem apply_SW (p q : Pos) : (⟨0, p⟩ : Motion).apply q = p + q := by
  simp [Motion.apply, rotate_zero]

theorem apply_SE (p q : Pos) : (⟨3, p⟩ : Motion).apply q = p + rotate 3 q := rfl

theorem headHalf_SW (p q : Pos) : headHalf ⟨0, p⟩ q ↔ aC p ≤ aC q := by
  simp [headHalf, rotate_zero, aC]

theorem headHalf_SE (p q : Pos) : headHalf ⟨3, p⟩ q ↔ bC p ≤ bC q := by
  unfold headHalf
  rw [show rotate (3 : Heading) seedShift = shiftSE by decide]
  rfl

theorem SW_straight (p : Pos) (k : ℕ) :
    (⟨0, p⟩ : Motion) * ⟨0, k • seedShift⟩ = ⟨0, p + k • seedShift⟩ := by
  rw [mul_def]; simp [rotate_zero]

theorem SE_straight (p : Pos) (k : ℕ) :
    (⟨3, p⟩ : Motion) * ⟨0, k • seedShift⟩ = ⟨3, p + rotate 3 (k • seedShift)⟩ := by
  rw [mul_def]; simp

theorem SW_left (p : Pos) : (⟨0, p⟩ : Motion) * gL = ⟨3, p + gL.trans⟩ := by
  rw [mul_def]; simp [gL, rotate_zero]

theorem SE_right (p : Pos) : (⟨3, p⟩ : Motion) * gR = ⟨0, p + rotate 3 gR.trans⟩ := by
  rw [mul_def]; simp only [gR]; congr 1

theorem aC_gL : aC gL.trans = 166 := by decide
theorem bC_gL : bC gL.trans = 26 := by decide
theorem aC_gR : aC (rotate 3 gR.trans) = 34 := by decide
theorem bC_gR : bC (rotate 3 gR.trans) = 122 := by decide

/-! ## The constants: trail width and gadget reach -/

theorem seed_black_bC : ∀ q ∈ seed.black, -6 ≤ bC q ∧ bC q ≤ 14 := by decide +kernel
theorem seed_first_period_bC : ∀ i < 104, -6 ≤ bC (run i seed).pos ∧ bC (run i seed).pos ≤ 14 := by
  decide +kernel

theorem seed_road_bC (n : ℕ) : -6 ≤ bC (run n seed).pos ∧ bC (run n seed).pos ≤ 14 := by
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 104 ∧ n = j * 104 + i :=
    ⟨n / 104, n % 104, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod' n 104).symm⟩
  rw [seed_pos, bC_add, bC_nsmul, add_zero]
  exact seed_first_period_bC i hi

theorem seed_road_aC (n : ℕ) : 0 ≤ aC (run n seed).pos := seed_ahead n

/-- Every cell the seed's trail can leave: original cells or cells it has stood on. -/
theorem seedSet_bounds (n : ℕ) :
    ∀ q ∈ seed.black ∪ (traj seed n).toFinset, 0 ≤ aC q ∧ -6 ≤ bC q ∧ bC q ≤ 14 := by
  intro q hq
  rcases Finset.mem_union.1 hq with h | h
  · exact ⟨seed_black_ahead q h, seed_black_bC q h⟩
  · obtain ⟨i, -, rfl⟩ := mem_traj_iff.1 (List.mem_toFinset.1 h)
    exact ⟨seed_road_aC i, seed_road_bC i⟩

theorem modelL_aC :
    ∀ q ∈ (seed.addBlack {cellL}).black ∪ (traj (seed.addBlack {cellL}) 2599).toFinset,
      aC q ≤ 172 := by native_decide

theorem modelR_bC : ∀ q ∈ traj (seed.addBlack {cellR}) 7811, bC q ≤ 106 := by native_decide

/-! ## The junk invariant -/

/-- At a south-west head at `p`, all own junk is behind the line. -/
def OwnSW (p : Pos) (Jo : Finset Pos) : Prop := ∀ j ∈ Jo, aC j < aC p

/-- At a south-east head at `p`, all own junk is behind the line or far back, and behind the
line the next right turn will create. -/
def OwnSE (p : Pos) (Jo : Finset Pos) : Prop :=
  ∀ j ∈ Jo, aC j < aC p + 34 ∧ (bC j < bC p ∨ aC j < aC p - 106)

theorem OwnSW.straight {p : Pos} {Jo : Finset Pos} (h : OwnSW p Jo) (k : ℕ) :
    OwnSW (p + k • seedShift) (Jo ∪ junkStraight ⟨0, p⟩ k) := by
  intro j hj
  rcases Finset.mem_union.1 hj with hj | hj
  · have := h j hj; rw [aC_add, aC_nsmul]; have : (0 : ℤ) ≤ 8 * k := (by positivity); linarith
  · have := (Finset.mem_filter.1 hj).2
    rw [SW_straight, headHalf_SW] at this
    linarith

theorem OwnSW.left {p : Pos} {Jo : Finset Pos} (h : OwnSW p Jo) :
    OwnSE (p + gL.trans) (Jo ∪ junkTurn ⟨0, p⟩ cellL 2599 gL) := by
  intro j hj
  rw [aC_add, aC_gL, bC_add, bC_gL]
  rcases Finset.mem_union.1 hj with hj | hj
  · have := h j hj; exact ⟨by linarith, Or.inr (by linarith)⟩
  · obtain ⟨hm, hbeh⟩ := Finset.mem_filter.1 hj
    rw [SW_left, headHalf_SE, bC_add, bC_gL] at hbeh
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hm
    rw [apply_SW, aC_add]
    have := modelL_aC q₀ hq₀
    exact ⟨by linarith, Or.inl (by rw [apply_SW] at hbeh; linarith)⟩

theorem OwnSE.straight {p : Pos} {Jo : Finset Pos} (h : OwnSE p Jo) (k : ℕ) :
    OwnSE (p + rotate 3 (k • seedShift)) (Jo ∪ junkStraight ⟨3, p⟩ k) := by
  intro j hj
  rw [aC_add, aC_rot3, bC_nsmul, bC_add, bC_rot3, aC_nsmul]
  rcases Finset.mem_union.1 hj with hj | hj
  · obtain ⟨h1, h2⟩ := h j hj
    have : (0 : ℤ) ≤ 8 * k := by positivity
    exact ⟨by linarith, h2.imp (fun h => by linarith) (fun h => by linarith)⟩
  · obtain ⟨hm, hbeh⟩ := Finset.mem_filter.1 hj
    rw [SE_straight, headHalf_SE, bC_add, bC_rot3, aC_nsmul] at hbeh
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hm
    rw [apply_SE, aC_add, aC_rot3]
    have := (seedSet_bounds _ q₀ hq₀).2.1
    exact ⟨by linarith, Or.inl (by rw [apply_SE] at hbeh; linarith)⟩

theorem OwnSE.right {p : Pos} {Jo : Finset Pos} (h : OwnSE p Jo) :
    OwnSW (p + rotate 3 gR.trans) (Jo ∪ junkTurn ⟨3, p⟩ cellR 7811 gR) := by
  intro j hj
  rw [aC_add, aC_gR]
  rcases Finset.mem_union.1 hj with hj | hj
  · exact (h j hj).1
  · have := (Finset.mem_filter.1 hj).2
    rw [SE_right, headHalf_SW, aC_add, aC_gR] at this
    linarith

/-! ## Own junk stays off every road -/

theorem OwnSW.off_road {p : Pos} {Jo : Finset Pos} (h : OwnSW p Jo) (n : ℕ) :
    (⟨0, p⟩ : Motion).apply (run n seed).pos ∉ Jo := fun hm => by
  have := h _ hm; rw [apply_SW, aC_add] at this; have := seed_road_aC n; linarith

theorem OwnSW.off_left {p : Pos} {Jo : Finset Pos} (h : OwnSW p Jo) (i : ℕ) (hi : i < 2599) :
    (⟨0, p⟩ : Motion).apply (run i (seed.addBlack {cellL})).pos ∉ Jo := fun hm => by
  have := h _ hm; rw [apply_SW, aC_add] at this
  have := modelL_reads _ (mem_traj hi)
  unfold aC at *; linarith

theorem OwnSE.off_road {p : Pos} {Jo : Finset Pos} (h : OwnSE p Jo) (n : ℕ) :
    (⟨3, p⟩ : Motion).apply (run n seed).pos ∉ Jo := fun hm => by
  obtain ⟨-, h2⟩ := h _ hm
  rw [apply_SE, aC_add, aC_rot3, bC_add, bC_rot3] at h2
  have := seed_road_aC n; have := (seed_road_bC n).2
  rcases h2 with h2 | h2 <;> linarith

theorem OwnSE.off_right {p : Pos} {Jo : Finset Pos} (h : OwnSE p Jo) (i : ℕ) (hi : i < 7811) :
    (⟨3, p⟩ : Motion).apply (run i (seed.addBlack {cellR})).pos ∉ Jo := fun hm => by
  obtain ⟨-, h2⟩ := h _ hm
  rw [apply_SE, aC_add, aC_rot3, bC_add, bC_rot3] at h2
  have h3 := modelR_reads _ (mem_traj hi)
  have h4 := modelR_bC _ (mem_traj hi)
  unfold aC at *
  rcases h2 with h2 | h2 <;> linarith

theorem OwnSW.off_pattern {p : Pos} {Jo : Finset Pos} (h : OwnSW p Jo) :
    ∀ e ∈ Jo, e ∉ (seed.move ⟨0, p⟩).black := fun e he hp => by
  simp only [State.move, Finset.mem_image] at hp
  obtain ⟨q₀, hq₀, rfl⟩ := hp
  have := h _ he; rw [apply_SW, aC_add] at this
  have := seed_black_ahead q₀ hq₀; unfold aC at *; linarith

theorem OwnSE.off_pattern {p : Pos} {Jo : Finset Pos} (h : OwnSE p Jo) :
    ∀ e ∈ Jo, e ∉ (seed.move ⟨3, p⟩).black := fun e he hp => by
  simp only [State.move, Finset.mem_image] at hp
  obtain ⟨q₀, hq₀, rfl⟩ := hp
  obtain ⟨-, h2⟩ := h _ he
  rw [apply_SE, aC_add, aC_rot3, bC_add, bC_rot3] at h2
  have := seed_black_ahead q₀ hq₀; have := (seed_black_bC q₀ hq₀).2
  unfold aC at *
  rcases h2 with h2 | h2 <;> linarith

/-! ## Staircase paths -/

/-- A head facing south-west (`true`) or south-east (`false`) at `p`. -/
def head (sw : Bool) (p : Pos) : Motion := if sw then ⟨0, p⟩ else ⟨3, p⟩

/-- The gadgets of a staircase: for each distance `d`, go straight `d` periods, then turn
(left from south-west, right from south-east). -/
def stairGadgets : Bool → List ℕ → List Gadget
  | _, [] => []
  | true, d :: ds => .straight d :: .left :: stairGadgets false ds
  | false, d :: ds => .straight d :: .right :: stairGadgets true ds

/-- Where a head ends up after a staircase. -/
def stairEnd : Bool → Pos → List ℕ → Bool × Pos
  | sw, p, [] => (sw, p)
  | true, p, d :: ds => stairEnd false (p + d • seedShift + gL.trans) ds
  | false, p, d :: ds => stairEnd true (p + rotate 3 (d • seedShift) + rotate 3 gR.trans) ds

theorem pathElt_stair : ∀ (sw : Bool) (p : Pos) (ds : List ℕ),
    pathElt (head sw p) (stairGadgets sw ds) = head (stairEnd sw p ds).1 (stairEnd sw p ds).2
  | sw, p, [] => rfl
  | true, p, d :: ds => by
    simp only [stairGadgets, pathElt, Gadget.elt, head, ite_true, SW_straight, SW_left, stairEnd]
    exact pathElt_stair false _ ds
  | false, p, d :: ds => by
    simp only [stairGadgets, pathElt, Gadget.elt, head, Bool.false_eq_true, ite_false,
      SE_straight, SE_right, stairEnd]
    exact pathElt_stair true _ ds

/-- **The layout conditions for a staircase.** Only the static set `O` of the layout's extra
cells (switch cells of every branch) needs checking: roads and collisions avoid it, except the
switch being used, and remaining switches of this path lie ahead. The path's own debris is
handled by the staircase invariant. -/
def StairOK (O : Finset Pos) : Finset Pos → Bool → Pos → List ℕ → Prop
  | _, sw, p, [] =>
      (∀ n, (head sw p).apply (run n seed).pos ∉ O) ∧ (∀ e ∈ O, e ∉ (seed.move (head sw p)).black)
  | K, true, p, d :: ds =>
      (∀ i < d * 104, (⟨0, p⟩ : Motion).apply (run i seed).pos ∉ O) ∧
      (∀ q ∈ K, headHalf ⟨0, p + d • seedShift⟩ q) ∧
      (⟨0, p + d • seedShift⟩ : Motion).apply cellL ∈ K ∧
      (∀ i < 2599, (⟨0, p + d • seedShift⟩ : Motion).apply (run i (seed.addBlack {cellL})).pos ∉
        O.erase ((⟨0, p + d • seedShift⟩ : Motion).apply cellL)) ∧
      (∀ q ∈ K.erase ((⟨0, p + d • seedShift⟩ : Motion).apply cellL),
        headHalf ⟨3, p + d • seedShift + gL.trans⟩ q) ∧
      StairOK O (K.erase ((⟨0, p + d • seedShift⟩ : Motion).apply cellL)) false
        (p + d • seedShift + gL.trans) ds
  | K, false, p, d :: ds =>
      (∀ i < d * 104, (⟨3, p⟩ : Motion).apply (run i seed).pos ∉ O) ∧
      (∀ q ∈ K, headHalf ⟨3, p + rotate 3 (d • seedShift)⟩ q) ∧
      (⟨3, p + rotate 3 (d • seedShift)⟩ : Motion).apply cellR ∈ K ∧
      (∀ i < 7811, (⟨3, p + rotate 3 (d • seedShift)⟩ : Motion).apply
        (run i (seed.addBlack {cellR})).pos ∉
        O.erase ((⟨3, p + rotate 3 (d • seedShift)⟩ : Motion).apply cellR)) ∧
      (∀ q ∈ K.erase ((⟨3, p + rotate 3 (d • seedShift)⟩ : Motion).apply cellR),
        headHalf ⟨0, p + rotate 3 (d • seedShift) + rotate 3 gR.trans⟩ q) ∧
      StairOK O (K.erase ((⟨3, p + rotate 3 (d • seedShift)⟩ : Motion).apply cellR)) true
        (p + rotate 3 (d • seedShift) + rotate 3 gR.trans) ds

/-- The own-junk invariant for either direction. -/
def Own (sw : Bool) (p : Pos) (Jo : Finset Pos) : Prop := if sw then OwnSW p Jo else OwnSE p Jo

theorem not_mem_union {a : Pos} {O Jo : Finset Pos} (h1 : a ∉ O) (h2 : a ∉ Jo) : a ∉ O ∪ Jo :=
  fun h => (Finset.mem_union.1 h).elim h1 h2

theorem not_mem_erase_union {a b : Pos} {O Jo : Finset Pos} (h1 : a ∉ O.erase b) (h2 : a ∉ Jo) :
    a ∉ (O ∪ Jo).erase b := fun h => by
  obtain ⟨hne, hm⟩ := Finset.mem_erase.1 h
  rcases Finset.mem_union.1 hm with hm | hm
  · exact h1 (Finset.mem_erase.2 ⟨hne, hm⟩)
  · exact h2 hm

/-- **Staircase conditions imply the path conditions.** -/
theorem stair_pathOK (O : Finset Pos) : ∀ (ds : List ℕ) (sw : Bool) (p : Pos) (K Jo : Finset Pos),
    Own sw p Jo → StairOK O K sw p ds → PathOK (head sw p) (O ∪ Jo) K (stairGadgets sw ds)
  | [], sw, p, K, Jo, hown, hok => by
    cases sw
    · have hown' : OwnSE p Jo := hown
      exact ⟨fun n => not_mem_union (hok.1 n) (hown'.off_road n), fun e he =>
        (Finset.mem_union.1 he).elim (hok.2 e) (hown'.off_pattern e)⟩
    · have hown' : OwnSW p Jo := hown
      exact ⟨fun n => not_mem_union (hok.1 n) (hown'.off_road n), fun e he =>
        (Finset.mem_union.1 he).elim (hok.2 e) (hown'.off_pattern e)⟩
  | d :: ds, true, p, K, Jo, hown, hok => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
    have hown' : OwnSW p Jo := hown
    have hS := hown'.straight d
    have hT := hS.left
    change PathOK ⟨0, p⟩ (O ∪ Jo) K (.straight d :: .left :: stairGadgets false ds)
    refine ⟨fun i _ => not_mem_union (h1 i ‹_›) (hown'.off_road i),
      by rw [SW_straight]; exact h2, ?_⟩
    rw [SW_straight, Finset.union_assoc O Jo]
    refine ⟨h3, fun i hi => not_mem_erase_union (h4 i hi) (hS.off_left i hi),
      by rw [SW_left]; exact h5, ?_⟩
    rw [SW_left, Finset.union_assoc O (Jo ∪ junkStraight ⟨0, p⟩ d)]
    exact stair_pathOK O ds false _ _ _ hT h6
  | d :: ds, false, p, K, Jo, hown, hok => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
    have hown' : OwnSE p Jo := hown
    have hS := hown'.straight d
    have hT := hS.right
    change PathOK ⟨3, p⟩ (O ∪ Jo) K (.straight d :: .right :: stairGadgets true ds)
    refine ⟨fun i _ => not_mem_union (h1 i ‹_›) (hown'.off_road i),
      by rw [SE_straight]; exact h2, ?_⟩
    rw [SE_straight, Finset.union_assoc O Jo]
    refine ⟨h3, fun i hi => not_mem_erase_union (h4 i hi) (hS.off_right i hi),
      by rw [SE_right]; exact h5, ?_⟩
    rw [SE_right, Finset.union_assoc O (Jo ∪ junkStraight ⟨3, p⟩ d)]
    exact stair_pathOK O ds true _ _ _ hT h6

theorem stairEnd_dir : ∀ (sw : Bool) (p : Pos) (ds : List ℕ),
    (stairEnd sw p ds).1 = if ds.length % 2 = 0 then sw else !sw
  | sw, p, [] => by simp [stairEnd]
  | true, p, d :: ds => by
    rw [stairEnd, stairEnd_dir false _ ds, List.length_cons]
    by_cases h : ds.length % 2 = 0
    · simp [h, Nat.succ_mod_two_eq_one_iff.2 h]
    · have : (ds.length + 1) % 2 = 0 := by omega
      simp [h, this]
  | false, p, d :: ds => by
    rw [stairEnd, stairEnd_dir true _ ds, List.length_cons]
    by_cases h : ds.length % 2 = 0
    · simp [h, Nat.succ_mod_two_eq_one_iff.2 h]
    · have : (ds.length + 1) % 2 = 0 := by omega
      simp [h, this]

theorem head_true_zero : head true 0 = 1 := by simp [head, one_def]

/-- **The staircase theorem.** Start from the seed plus extra cells `X`, among them the path's
switch cells `K`, all ahead of the start. If the staircase conditions hold, the ant ends on a
highway, heading **south-west after an even number of turns and south-east after an odd
number**. -/
theorem stair_correct (X K : Finset Pos) (ds : List ℕ) (hK : K ⊆ X)
    (hKH : ∀ q ∈ K, headHalf 1 q) (hok : StairOK X K true 0 ds) :
    IsHighway (seed.addBlack X) (pathTime (stairGadgets true ds)) 104 ∧
      (run (pathTime (stairGadgets true ds) + 104) (seed.addBlack X)).pos -
        (run (pathTime (stairGadgets true ds)) (seed.addBlack X)).pos =
        if ds.length % 2 = 0 then seedShift else shiftSE := by
  have hown : Own true 0 ∅ := fun j hj => by simp at hj
  have hpath := stair_pathOK X ds true 0 K ∅ hown hok
  rw [Finset.union_empty, head_true_zero] at hpath
  have h := path_correct _ 1 X K _ (Inv.init X K hK hKH) hpath
  refine ⟨h.1, ?_⟩
  rw [h.2, ← head_true_zero, pathElt_stair, stairEnd_dir]
  by_cases hp : ds.length % 2 = 0
  · simp only [hp, ite_true, head]; exact rotate_zero _
  · simp only [hp, ite_false, head, Bool.not_true, Bool.false_eq_true]
    decide

/-! ## Checking the conditions for a concrete layout -/

/-- A cell behind a head's line is never on its road. -/
theorem off_road_behind (g : Motion) {o : Pos} (h : ¬ headHalf g o) (n : ℕ) :
    g.apply (run n seed).pos ≠ o := fun e =>
  h (e ▸ (headHalf_at g _).2 ((headHalf_one _).2 (seed_ahead n)))

/-- A cell behind a head's line is not part of its pattern. -/
theorem off_pattern_behind (g : Motion) {o : Pos} (h : ¬ headHalf g o) :
    o ∉ (seed.move g).black := fun hp => by
  simp only [State.move, Finset.mem_image] at hp
  obtain ⟨q₀, hq₀, rfl⟩ := hp
  exact h ((headHalf_at g _).2 ((headHalf_one _).2 (seed_black_ahead q₀ hq₀)))

/-- **The one-bit checker as a staircase**: one leg of length 0 and one left turn. The
staircase conditions are met, so the ant runs away south-east. -/
theorem one_bit_via_stairs :
    IsHighway (seed.addBlack {cellL}) (pathTime (stairGadgets true [0])) 104 ∧
      (run (pathTime (stairGadgets true [0]) + 104) (seed.addBlack {cellL})).pos -
        (run (pathTime (stairGadgets true [0])) (seed.addBlack {cellL})).pos = shiftSE := by
  have hbehind : ¬ headHalf ⟨3, (0 : Pos) + (0 : ℕ) • seedShift + gL.trans⟩ cellL := by
    rw [headHalf_SE]; decide
  have hok : StairOK {cellL} {cellL} true 0 [0] := by
    refine ⟨fun i hi => absurd hi (by simp), fun q hq => ?_, ?_, fun i _ hm => ?_,
      fun q hq => ?_, fun n hm => ?_, fun e he hp => ?_⟩
    · rw [Finset.mem_singleton] at hq; subst hq; rw [headHalf_SW]; decide
    · rw [apply_SW]; simp
    · rw [apply_SW] at hm; simp at hm
    · rw [apply_SW] at hq; simp at hq
    · rw [Finset.mem_singleton] at hm
      exact off_road_behind _ hbehind n hm
    · rw [Finset.mem_singleton] at he; subst he
      exact off_pattern_behind _ hbehind hp
  have h := stair_correct {cellL} {cellL} [0] le_rfl (fun q hq => by
    rw [Finset.mem_singleton] at hq; subst hq; rw [← head_true_zero]
    change headHalf ⟨0, 0⟩ cellL; rw [headHalf_SW]; decide) hok
  simpa using h

end Ant
