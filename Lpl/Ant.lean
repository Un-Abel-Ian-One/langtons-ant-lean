import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Basic

/-!
# Langton's ant, defined algebraically

Each part of the ant is an algebraic object:

* cell colour : the field 𝔽₂ = `ZMod 2`  (white = 0, black = 1; flipping = adding 1)
* heading     : the cyclic group ℤ/4 = `ZMod 4`  (turn right = +1, turn left = −1)
* position    : the lattice ℤ² = `ℤ × ℤ`
* grid        : the finite set of black cells (every other cell is white)

Rule: on a white cell, turn right; on a black cell, turn left.
Then flip the cell's colour and step forward one cell.
-/

-- Everything below is named `Ant.something`, so it won't clash with Mathlib names.
namespace Ant

/-! ## The algebraic pieces -/

-- `abbrev` introduces a name for an existing type: a transparent alias.
abbrev Pos := ℤ × ℤ
abbrev Heading := ZMod 4
abbrev Color := ZMod 2

/-- The full state of the system: where the ant is, which way it faces,
and which cells are black. Using a `Finset` builds in the assumption
that only finitely many cells are black. -/
structure State where
  pos : Pos
  heading : Heading
  black : Finset Pos

/-- The colour of cell `p`, as an element of 𝔽₂. -/
def State.color (s : State) (p : Pos) : Color :=
  if p ∈ s.black then 1 else 0

/-- "Cosine" and "sine" of `h` quarter-turns (clockwise). -/
def cs (h : Heading) : ℤ := if h = 0 then 1 else if h = 2 then -1 else 0
def sn (h : Heading) : ℤ := if h = 1 then 1 else if h = 3 then -1 else 0

/-- Rotate a vector clockwise by `h` quarter-turns: the usual rotation matrix.
This is how ℤ/4 acts on ℤ². -/
def rotate (h : Heading) (v : Pos) : Pos :=
  (cs h * v.1 + sn h * v.2, -(sn h * v.1) + cs h * v.2)

/-- Unit vector for each heading: north `(0,1)` rotated by `h` quarter-turns,
so 0 = north, 1 = east, 2 = south, 3 = west. -/
def delta (h : Heading) : Pos := rotate h (0, 1)

/-! ### ℤ/4 acts on ℤ² by rotations
The angle-addition formulas hold for all 16 pairs of headings; `decide` checks
every case by computation. Everything else then follows by algebra (`ring`). -/

theorem cs_add : ∀ a b : Heading, cs (a + b) = cs a * cs b - sn a * sn b := by decide
theorem sn_add : ∀ a b : Heading, sn (a + b) = sn a * cs b + cs a * sn b := by decide

@[simp] theorem rotate_zero (v : Pos) : rotate 0 v = v := by
  simp [rotate, show cs 0 = 1 by decide, show sn 0 = 0 by decide]

theorem rotate_add (a b : Heading) (v : Pos) :
    rotate (a + b) v = rotate a (rotate b v) := by
  simp only [rotate, cs_add, sn_add, Prod.mk.injEq]
  constructor <;> ring

theorem rotate_add_vec (h : Heading) (v w : Pos) :
    rotate h (v + w) = rotate h v + rotate h w := by
  simp only [rotate, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem rotate_neg_vec (h : Heading) (v : Pos) : rotate h (-v) = -rotate h v := by
  simp only [rotate, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk, Prod.mk.injEq]
  constructor <;> ring

@[simp] theorem rotate_zero_vec (h : Heading) : rotate h 0 = 0 := by
  simp [rotate]

/-- Turning by `b` then by `a` points the ant along `rotate a (delta b)`. -/
theorem delta_add (a b : Heading) : delta (a + b) = rotate a (delta b) := by
  simp [delta, rotate_add]

/-- How much the heading changes on a cell of colour `c`:
white (0) ↦ +1 (right), black (1) ↦ −1 (left). -/
def turn (c : Color) : Heading :=
  if c = 0 then 1 else -1

/-! ## The dynamics -/

/-- One step of the ant. -/
def step (s : State) : State :=
  let c := s.color s.pos
  let h := s.heading + turn c
  { pos := s.pos + delta h
    heading := h
    -- flip the cell under the ant: white → black (insert), black → white (erase)
    black := if c = 0 then insert s.pos s.black else s.black.erase s.pos }

/-- `run n s` is the state after `n` steps: the n-fold iterate `step^[n]`. -/
def run (n : ℕ) (s : State) : State := step^[n] s

/-- The classical start: an all-white grid, ant at the origin facing north. -/
def start : State := ⟨(0, 0), 0, ∅⟩

/-! ## First theorems: the step rule really is algebra -/

/-- Two facts about 𝔽₂ that `simp` needs; `decide` proves them by computation. -/
theorem one_ne_zero₂ : (1 : Color) ≠ 0 := by decide
theorem one_add_one₂ : (1 : Color) + 1 = 0 := by decide

/-- Flipping the colour under the ant is addition of 1 in 𝔽₂. -/
theorem color_step_self (s : State) :
    (step s).color s.pos = s.color s.pos + 1 := by
  dsimp only [step, State.color]
  by_cases h : s.pos ∈ s.black <;> simp [h, one_ne_zero₂, one_add_one₂]

/-- Every other cell keeps its colour. -/
theorem color_step_other (s : State) (p : Pos) (hp : p ≠ s.pos) :
    (step s).color p = s.color p := by
  dsimp only [step, State.color]
  by_cases h : s.pos ∈ s.black <;> simp [h, hp, one_ne_zero₂]

/-- The ant always turns by exactly ±1 in ℤ/4: a 90° turn, never straight on. -/
theorem heading_step (s : State) :
    (step s).heading = s.heading + 1 ∨ (step s).heading = s.heading - 1 := by
  dsimp only [step, turn]
  split_ifs <;> simp [sub_eq_add_neg]

/-! ## Running it -/

/-- Draw the cells in the window `[x0, x1] × [y0, y1]`, north at the top.
`#` = black, `.` = white, `A` = the ant. -/
def render (s : State) (x0 x1 y0 y1 : ℤ) : String := Id.run do
  let mut out := ""
  for j in List.range (y1 - y0 + 1).toNat do
    let y := y1 - j
    for i in List.range (x1 - x0 + 1).toNat do
      let p : Pos := (x0 + i, y)
      out := out.push (if p = s.pos then 'A' else if p ∈ s.black then '#' else '.')
    out := out.push '\n'
  return out

end Ant
