import Lpl.Route

/-!
# Lane changes: an edge from any switch output to any merge road

The edges of a branching-program layout run south-east, on **lanes** `x + y = const`, and a head
on a lane moves **along** it (`x - y` grows by 4 each period). An edge must take a switch's
output head to a node's merge road: another lane and another place along. Two staircase steps
do it:

* **up** (`laneUp u`): a left turn (to north-east), `u` periods, a right turn: lane `+74 + 4u`,
  along `+100`;
* **down** (`laneDown d`): a right turn (to south-west), `d` periods, a left turn: lane
  `-100 - 4d`, along `+74`.

An **edge** (`edgePieces s₀ u s d n`) is a road of `s₀` periods, an up step, a road of `s`, a down
step and a road of `n`: lane `-26 + 4(u - d)`, along `174 + 4(s₀ + s + n)` (**`edge_end`**, for all
parameters). So one shape reaches every lane difference `≡ 2 (mod 4)`, above or below, at every
place far enough along with the matching residue.

**`edgePlan`** computes an edge from a source head to a target head (both heading south-east), and
**`edgePlan_end`** proves that the edge it returns ends exactly at the target. Nothing here is a
finite fact: whether an edge's turns keep clear of the rest of a layout is checked with the
route (`routeOK`) of the layout it is in.
-/

namespace Ant

/-! ## The pieces -/

/-- Up a lane: left turn, `u` periods north-east, right turn. -/
def laneUp (u : ℕ) : List Piece := [.turnL, .road u, .turnR]

/-- Down a lane: right turn, `d` periods south-west, left turn. -/
def laneDown (d : ℕ) : List Piece := [.turnR, .road d, .turnL]

/-- An edge: `s₀` periods, up, `s` periods, down, `n` periods. -/
def edgePieces (s₀ u s d n : ℕ) : List Piece :=
  [.road s₀] ++ laneUp u ++ [.road s] ++ laneDown d ++ [.road n]

/-! ## Where an edge ends -/

theorem routeEnd_append (A B : List Piece) (h : Motion) :
    routeEnd (A ++ B) h = routeEnd B (routeEnd A h) := by
  induction A generalizing h with
  | nil => rfl
  | cons G A ih => exact ih _

theorem routeTime_append (A B : List Piece) : routeTime (A ++ B) = routeTime B + routeTime A := by
  induction A with
  | nil => simp [routeTime]
  | cons G A ih => simp only [List.cons_append, routeTime, ih]; omega

/-- The motion of an edge, as a product. -/
theorem edgePieces_end (s₀ u s d n : ℕ) (h : Motion) :
    routeEnd (edgePieces s₀ u s d n) h =
      h * fwd s₀ * gL * fwd u * gR * fwd s * gR * fwd d * gL * fwd n := by
  simp [edgePieces, laneUp, laneDown, routeEnd, Piece.start, Piece.out]

theorem rotate_two (q : Pos) : rotate 2 q = (-q.1, -q.2) := by
  unfold rotate cs sn
  ext <;> simp (config := {decide := true})

theorem rotate_one (q : Pos) : rotate 1 q = (q.2, -q.1) := by
  unfold rotate cs sn
  ext <;> simp (config := {decide := true})

theorem fwd_trans (k : ℕ) : (fwd k).trans = (-2 * (k : ℤ), -2 * (k : ℤ)) := by
  simp [fwd, seedShift, mul_comm]

/-! One step of an edge: a head heading south-east (`3`), north-east (`2`) or south-west (`0`). -/

theorem SE_fwd (p : Pos) (k : ℕ) :
    (⟨3, p⟩ : Motion) * fwd k = ⟨3, p + (2 * (k : ℤ), -2 * (k : ℤ))⟩ := by
  rw [mul_def, rotate_three, fwd_trans]
  ext <;> simp [fwd]

theorem SE_gL (p : Pos) : (⟨3, p⟩ : Motion) * gL = ⟨2, p + (48, -35)⟩ := by
  rw [mul_def, rotate_three]
  congr 1

theorem NE_fwd (p : Pos) (k : ℕ) :
    (⟨2, p⟩ : Motion) * fwd k = ⟨2, p + (2 * (k : ℤ), 2 * (k : ℤ))⟩ := by
  rw [mul_def, rotate_two, fwd_trans]
  ext <;> simp [fwd]

theorem NE_gR (p : Pos) : (⟨2, p⟩ : Motion) * gR = ⟨3, p + (39, 22)⟩ := by
  rw [mul_def, rotate_two]
  congr 1

theorem SE_gR (p : Pos) : (⟨3, p⟩ : Motion) * gR = ⟨0, p + (22, -39)⟩ := by
  rw [mul_def, rotate_three]
  congr 1

theorem SW_fwd (p : Pos) (k : ℕ) :
    (⟨0, p⟩ : Motion) * fwd k = ⟨0, p + (-2 * (k : ℤ), -2 * (k : ℤ))⟩ := by
  rw [mul_def, rotate_zero, fwd_trans]
  ext <;> simp [fwd]

theorem SW_gL (p : Pos) : (⟨0, p⟩ : Motion) * gL = ⟨3, p + (-35, -48)⟩ := by
  rw [mul_def, rotate_zero]; ext <;> simp [gL]

/-- **Where an edge ends**: from a head heading south-east at `t`, the head heading south-east at
`t + (74 + 2(u - d) + 2(s₀ + s + n), -100 + 2(u - d) - 2(s₀ + s + n))`: lane `-26 + 4(u - d)`,
along `174 + 4(s₀ + s + n)`. -/
theorem edge_end (t : Pos) (s₀ u s d n : ℕ) :
    routeEnd (edgePieces s₀ u s d n) ⟨3, t⟩ =
      ⟨3, t + (74 + 2 * ((u : ℤ) - d) + 2 * ((s₀ : ℤ) + s + n),
        -100 + 2 * ((u : ℤ) - d) - 2 * ((s₀ : ℤ) + s + n))⟩ := by
  rw [edgePieces_end, SE_fwd, SE_gL, NE_fwd, NE_gR, SE_fwd, SE_gR, SW_fwd, SW_gL, SE_fwd]
  congr 1
  ext <;> simp <;> ring

/-! ## Planning an edge -/

/-- The lane of a head: `x + y`. -/
def laneOf (h : Motion) : ℤ := h.trans.1 + h.trans.2

/-- How far along: `x - y`. -/
def alongOf (h : Motion) : ℤ := h.trans.1 - h.trans.2

/-- **An edge from `src` to `tgt`**, both heading south-east, with first road `s₀` and middle road
`s`: it exists when the lane difference is `2 (mod 4)` and the target is far enough along, with
along difference `2 (mod 4)`. -/
def edgePlan (s₀ s : ℕ) (src tgt : Motion) : Option (List Piece) :=
  let dl := laneOf tgt - laneOf src
  let da := alongOf tgt - alongOf src
  if src.rot = 3 ∧ tgt.rot = 3 ∧ dl % 4 = 2 ∧ da % 4 = 2 ∧ 174 + 4 * ((s₀ : ℤ) + s) ≤ da then
    some (edgePieces s₀ ((dl + 26) / 4).toNat s (-((dl + 26) / 4)).toNat
      ((da - 174) / 4 - s₀ - s).toNat)
  else none

/-- **A planned edge ends exactly at its target.** -/
theorem edgePlan_end {s₀ s : ℕ} {src tgt : Motion} {Ps : List Piece}
    (h : edgePlan s₀ s src tgt = some Ps) : routeEnd Ps src = tgt := by
  unfold edgePlan at h
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨h3, ht3, hl, ha, hfar⟩ := hc
  cases h
  obtain ⟨r, t⟩ := src
  obtain ⟨r', t'⟩ := tgt
  simp only at h3 ht3
  subst h3 ht3
  rw [edge_end]
  simp only [laneOf, alongOf] at hl ha hfar ⊢
  congr 1
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

end Ant
