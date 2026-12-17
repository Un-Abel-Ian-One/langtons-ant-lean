import Lpl.Move
import Lpl.Lanes

/-!
# Where each piece leaves its marks: boxes in lane and along

For the general correctness of compiled layouts, every piece's visited cells and its junk are
enclosed in **boxes** in lane and along coordinates (`du = x + y`, `dv = x - y`), where roads and
trails are thin. A quarter-turn swaps and negates the two coordinates, so a box moved by any
motion of `G` is again a box (`DBox.move`, `DBox.mem_move`).

* the turns and the merge roads: one box each for the cells their models visit and for their junk
  (`turnL_boxes`, `turnR_boxes`, `merge_boxes`: computed facts, one per piece);
* a road of `k` periods, for **every** `k` (`road_zone_box`, `road_junk_box`, standard axioms only):
  it visits lanes `-4k - 6` to `0` and leaves junk in lanes `-4k + 1` to `0`, along `-3` to `7`;
  so its junk lies behind its last head (lane `-4k`).

Each box sits behind the piece's last head in the head's own direction, and each piece visits only
cells ahead of its first head: adjacent pieces never meet, whatever the lengths of the roads.
-/

set_option linter.style.native false

namespace Ant

/-- Lane: `x + y`. -/
def du (p : Pos) : ℤ := p.1 + p.2

/-- Along: `x - y`. -/
def dv (p : Pos) : ℤ := p.1 - p.2

/-- A box in lane and along. -/
structure DBox where
  u0 : ℤ
  u1 : ℤ
  v0 : ℤ
  v1 : ℤ
  deriving DecidableEq, Repr

namespace DBox

/-- A cell is in the box. -/
def mem (b : DBox) (p : Pos) : Prop := b.u0 ≤ du p ∧ du p ≤ b.u1 ∧ b.v0 ≤ dv p ∧ dv p ≤ b.v1

instance (b : DBox) : DecidablePred b.mem := fun p => by unfold mem; infer_instance

/-- Rotated by quarter-turns. -/
def rot (b : DBox) (r : Heading) : DBox :=
  if r = 0 then b else if r = 1 then ⟨-b.v1, -b.v0, b.u0, b.u1⟩
  else if r = 2 then ⟨-b.u1, -b.u0, -b.v1, -b.v0⟩ else ⟨b.v0, b.v1, -b.u1, -b.u0⟩

/-- Moved by a motion: rotated, then shifted. -/
def move (m : Motion) (b : DBox) : DBox :=
  let r := b.rot m.rot
  ⟨r.u0 + du m.trans, r.u1 + du m.trans, r.v0 + dv m.trans, r.v1 + dv m.trans⟩

theorem heading_cases : ∀ r : Heading, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide

/-- **A moved box holds the moved cells.** -/
theorem mem_move {b : DBox} {p : Pos} (h : b.mem p) (m : Motion) : (b.move m).mem (m.apply p) := by
  obtain ⟨r, t⟩ := m
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [mem, move, Motion.apply, du, dv, Prod.fst_add, Prod.snd_add] at *
  rcases heading_cases r with rfl | rfl | rfl | rfl
  · simp only [rotate_zero, rot, ↓reduceIte]; omega
  · simp (config := {decide := true}) only [rotate_one, rot, ↓reduceIte]; omega
  · simp (config := {decide := true}) only [rotate_two, rot, ↓reduceIte]; omega
  · simp (config := {decide := true}) only [rotate_three, rot, ↓reduceIte]; omega

end DBox

/-! ## Turns and merges: computed once -/

def turnLZone : DBox := ⟨-86, 0, -9, 19⟩
def turnLJunk : DBox := ⟨-86, 0, -9, 12⟩
def turnRZone : DBox := ⟨-102, 0, -23, 53⟩
def turnRJunk : DBox := ⟨-102, 0, -16, 53⟩
def mergeZone (k : ℕ) : DBox := if k = 52 then ⟨-253, 13, -160, 12⟩ else ⟨-238, 13, -160, 16⟩
def mergeJunk (k : ℕ) : DBox := if k = 52 then ⟨-253, 13, -160, 12⟩ else ⟨-237, 13, -160, 16⟩

theorem turnL_boxes : (∀ q ∈ traj Piece.turnL.model Piece.turnL.time, turnLZone.mem q) ∧
    ∀ q ∈ Piece.turnL.junk, turnLJunk.mem q := by
  native_decide

theorem turnR_boxes : (∀ q ∈ traj Piece.turnR.model Piece.turnR.time, turnRZone.mem q) ∧
    ∀ q ∈ Piece.turnR.junk, turnRJunk.mem q := by
  native_decide

theorem merge_boxes : ∀ r ∈ mergeRoads,
    (∀ q ∈ traj (Piece.merge r.1 r.2).model (Piece.merge r.1 r.2).time, (mergeZone r.1).mem q) ∧
    ∀ q ∈ (Piece.merge r.1 r.2).junk, (mergeJunk r.1).mem q := by
  native_decide

/-! ## Roads: every length -/

theorem du_eq_aC (p : Pos) : du p = -(aC p) / 2 := by
  simp only [du, aC, dot, seedShift]; omega

theorem dv_eq_bC (p : Pos) : dv p = bC p / 2 := by
  simp only [dv, bC, dot, shiftSE]; omega

/-- **A road of `k` periods visits lanes `-4k - 6` to `0`, along `-3` to `7`.** -/
theorem road_zone_box (k : ℕ) :
    ∀ q ∈ traj (Piece.road k).model (Piece.road k).time,
      (⟨-4 * (k : ℤ) - 6, 0, -3, 7⟩ : DBox).mem q := by
  intro q hq
  have e : (Piece.road k).model = seed := by
    simp only [Piece.model, Piece.start, Piece.cells, State.move_one, State.addBlack_empty]
  rw [e] at hq
  obtain ⟨n, hn, rfl⟩ := mem_traj_iff.1 hq
  have hb := seed_road_bC n
  have ha := seed_road_aC n
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 104 ∧ n = j * 104 + i :=
    ⟨n / 104, n % 104, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod' n 104).symm⟩
  have hj : j < k := by
    by_contra hc
    have : k * 104 ≤ j * 104 := Nat.mul_le_mul_right _ (by omega)
    simp only [Piece.time] at hn
    omega
  have hr := seed_first_period_reach i hi
  rw [seed_pos] at ha hb ⊢
  rw [show seedReach = 20 from rfl] at hr
  simp only [DBox.mem, du, dv, aC, bC, dot, seedShift, shiftSE, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **A road of `k` periods leaves its junk in lanes `-4k + 1` to `0`, along `-3` to `7`**: behind
its last head, at lane `-4k`. -/
theorem road_junk_box (k : ℕ) :
    ∀ q ∈ (Piece.road k).junk, (⟨-4 * (k : ℤ) + 1, 0, -3, 7⟩ : DBox).mem q := by
  intro q hq
  have e : (Piece.road k).model = seed := by
    simp only [Piece.model, Piece.start, Piece.cells, State.move_one, State.addBlack_empty]
  simp only [Piece.junk, e, Piece.out, Piece.time] at hq
  have hbehind := road_debris_behind k hq
  have hAB : q ∈ (seed.move (fwd k)).black ∨ q ∈ (run (k * 104) seed).black := by
    unfold debris at hq
    simp only [Finset.mem_union, Finset.mem_sdiff] at hq
    rcases hq with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hbounds : aC q ≥ 0 - 8 * k ∧ -6 ≤ bC q ∧ bC q ≤ 14 ∧ (0 ≤ aC q) := by
    rcases hAB with h | h
    · simp only [State.move, Finset.mem_image] at h
      obtain ⟨p, hp, rfl⟩ := h
      have h1 := seed_black_bC p hp
      have h2 := seed_black_ahead p hp
      rw [fwd_apply, aC_add, bC_add, aC_nsmul, bC_nsmul]
      unfold aC at h2 ⊢
      refine ⟨by omega, by omega, by omega, by omega⟩
    · rcases black_subset _ _ q h with h' | h'
      · have h1 := seed_black_bC q h'
        have h2 := seed_black_ahead q h'
        unfold aC
        refine ⟨by omega, h1.1, h1.2, h2⟩
      · obtain ⟨n, -, rfl⟩ := mem_traj_iff.1 h'
        exact ⟨by have := seed_road_aC n; omega, (seed_road_bC n).1, (seed_road_bC n).2,
          seed_road_aC n⟩
  obtain ⟨-, hb1, hb2, ha⟩ := hbounds
  simp only [DBox.mem, du, dv, aC, bC, dot, seedShift, shiftSE] at hbehind hb1 hb2 ha ⊢
  refine ⟨by omega, by omega, by omega, by omega⟩

end Ant
