import Lpl.Ant
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Hom.Defs

/-!
# The walk as a group element, and the highway

* `Motion` is the group G = ℤ² ⋊ ℤ/4 of rigid motions of the grid
  (a quarter-turn rotation together with a translation).
* Each bit `c` the ant reads gives one step-motion `stepMotion c ∈ G`.
* A word of bits gives the product of its step-motions (`wordMotion`):
  a homomorphism from words of bits into G.

Main theorems:

* `frame_run`: after `n` steps, the ant's position and heading are its starting
  ones moved by `wordMotion` of the `n` bits it read.
  **The whole walk is one group element.**
* `frame_highway`: if the bits the ant reads repeat with period `p` from step `T`
  onwards, then the ant's motion every `p` steps is a fixed element `g ∈ G`,
  so after `k` periods it has moved by `g ^ k`.
-/

namespace Ant

/-! ## The motion group G = ℤ² ⋊ ℤ/4 -/

/-- A rigid motion: rotate by `rot` quarter-turns, and translate by `trans`
(measured in the ant's own frame of reference). -/
@[ext] structure Motion where
  rot : Heading
  trans : Pos
  deriving DecidableEq, Repr

/-- Composition "do `m`, then `n`". The second motion's translation is rotated
by the first one's rotation: this is the semidirect product. -/
instance : Mul Motion := ⟨fun m n => ⟨m.rot + n.rot, m.trans + rotate m.rot n.trans⟩⟩
instance : One Motion := ⟨⟨0, 0⟩⟩
instance : Inv Motion := ⟨fun m => ⟨-m.rot, rotate (-m.rot) (-m.trans)⟩⟩

theorem mul_def (m n : Motion) : m * n = ⟨m.rot + n.rot, m.trans + rotate m.rot n.trans⟩ := rfl
theorem one_def : (1 : Motion) = ⟨0, 0⟩ := rfl
theorem inv_def (m : Motion) : m⁻¹ = ⟨-m.rot, rotate (-m.rot) (-m.trans)⟩ := rfl

/-- `Motion` is a group: Lean checks the group axioms. -/
instance : Group Motion where
  mul_assoc a b c := by
    ext <;> simp [mul_def, rotate_add, rotate_add_vec, add_assoc]
  one_mul a := by ext <;> simp [mul_def, one_def]
  mul_one a := by ext <;> simp [mul_def, one_def]
  inv_mul_cancel a := by
    ext <;> simp [mul_def, inv_def, one_def, ← rotate_add_vec]

/-! ## How G moves the ant -/

/-- The ant's frame: where it is and which way it faces. -/
abbrev Frame := Pos × Heading

def State.frame (s : State) : Frame := (s.pos, s.heading)

/-- Apply a motion (given in the ant's own frame) to the ant's frame. -/
def act (f : Frame) (m : Motion) : Frame := (f.1 + rotate f.2 m.trans, f.2 + m.rot)

/-- Acting by `m` then by `n` is acting by `m * n`: a group action. -/
theorem act_mul (f : Frame) (m n : Motion) : act (act f m) n = act f (m * n) := by
  simp [act, mul_def, rotate_add, rotate_add_vec, add_assoc]

@[simp] theorem act_one (f : Frame) : act f 1 = f := by
  simp [act, one_def]

/-! ## The walk is a word of bits, and words map into G -/

/-- The bit the ant reads: the colour of the cell it is standing on. -/
def bit (s : State) : Color := s.color s.pos

/-- The motion of one step on a cell of colour `c`, in the ant's frame:
turn by `turn c`, then move one cell forward in the new direction. -/
def stepMotion (c : Color) : Motion := ⟨turn c, delta (turn c)⟩

/-- A word of bits ↦ the product of its step-motions. -/
def wordMotion (w : List Color) : Motion := (w.map stepMotion).prod

/-- `wordMotion` turns concatenation of words into multiplication in G. -/
theorem wordMotion_append (w w' : List Color) :
    wordMotion (w ++ w') = wordMotion w * wordMotion w' := by
  simp [wordMotion]

/-- The first `n` bits the ant reads, starting from state `s`. -/
def bits (s : State) : ℕ → List Color
  | 0 => []
  | n + 1 => bit s :: bits (step s) n

/-- One step moves the ant's frame by `stepMotion` of the bit it reads. -/
theorem frame_step (s : State) : (step s).frame = act s.frame (stepMotion (bit s)) := by
  simp [step, State.frame, act, stepMotion, bit, delta_add]

/-- **The whole walk is one group element**: after `n` steps, the ant's frame is
its starting frame moved by `wordMotion` of the `n` bits it read. -/
theorem frame_run (n : ℕ) (s : State) :
    (run n s).frame = act s.frame (wordMotion (bits s n)) := by
  induction n generalizing s with
  | zero => simp [run, bits, wordMotion]
  | succ n ih =>
    rw [run, Function.iterate_succ_apply, ← run, ih, frame_step, act_mul]
    simp [bits, wordMotion]

/-! ## Highways -/

/-- The bit read at step `n` of the run from `s`. -/
def readBit (s : State) (n : ℕ) : Color := bit (run n s)

/-- Reading `n` bits from step `m` is the same as looking up steps `m, …, m+n-1`. -/
theorem bits_run (s : State) (n m : ℕ) :
    bits (run m s) n = (List.range n).map (fun i => readBit s (m + i)) := by
  induction n generalizing m with
  | zero => simp [bits]
  | succ n ih =>
    have hstep : step (run m s) = run (m + 1) s := by
      simp only [run, Function.iterate_succ_apply']
    rw [bits, hstep, ih, List.range_succ_eq_map]
    simp [readBit, Nat.add_comm, Nat.add_left_comm]

/-- **Highway**: from step `T` on, the bits the ant reads repeat with period `p`. -/
def IsHighway (s : State) (T p : ℕ) : Prop :=
  0 < p ∧ ∀ n, T ≤ n → readBit s (n + p) = readBit s n

/-- The repeating word: the `p` bits of one period. -/
def cycleWord (s : State) (T p : ℕ) : List Color := bits (run T s) p

/-- The cycle as an element of G. -/
def cycle (s : State) (T p : ℕ) : Motion := wordMotion (cycleWord s T p)

/-- On a highway, the bits `k` periods later are the same bits. -/
theorem readBit_periodic {s : State} {T p : ℕ} (h : IsHighway s T p) (k i : ℕ) :
    readBit s (T + k * p + i) = readBit s (T + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : T + (k + 1) * p + i = (T + k * p + i) + p := by ring
    rw [this, h.2 _ (by omega), ih]

/-- **On a highway, every period moves the ant by the same group element**
`g = cycle s T p`, so after `k` periods it has moved by `g ^ k`. -/
theorem frame_highway {s : State} {T p : ℕ} (h : IsHighway s T p) (k : ℕ) :
    (run (T + k * p) s).frame = act (run T s).frame (cycle s T p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrun : run (T + (k + 1) * p) s = run p (run (T + k * p) s) := by
      rw [run, run, run, ← Function.iterate_add_apply]
      congr 1; ring
    have hword : bits (run (T + k * p) s) p = cycleWord s T p := by
      rw [cycleWord, bits_run, bits_run]
      exact List.map_congr_left (fun i _ => readBit_periodic h k i)
    rw [hrun, frame_run, hword, ← cycle, ih, act_mul, pow_succ]

/-! ## Abelian readouts cannot see the highway

Running the ant (see `Explore.lean`) shows the classic highway's cycle element is
`⟨0, (-2, 2)⟩`: no rotation, translation by (−2, 2). That element is a commutator,
so every homomorphism from `G` into an abelian group sends it to the identity. -/

/-- The highway's cycle element is the commutator `r t r⁻¹ t⁻¹` of the quarter-turn
`r = ⟨1, 0⟩` and the translation `t = ⟨0, (0, -2)⟩`. -/
theorem highway_elt_commutator :
    (⟨0, (-2, 2)⟩ : Motion) =
      ⟨1, 0⟩ * ⟨0, (0, -2)⟩ * (⟨1, 0⟩ : Motion)⁻¹ * (⟨0, (0, -2)⟩ : Motion)⁻¹ := by
  decide

/-- **Any homomorphism from G to an abelian group sends the highway's cycle to 1.**
This includes ℤ/2 = 𝔽₂ (as `Multiplicative (ZMod 2)`) and the additive group of
any ring or field. -/
theorem abelian_readout_trivial {A : Type*} [CommGroup A] (f : Motion →* A) :
    f ⟨0, (-2, 2)⟩ = 1 := by
  rw [highway_elt_commutator, map_mul, map_mul, map_mul, map_inv, map_inv,
    mul_right_comm (f _), mul_inv_cancel, one_mul, mul_inv_cancel]

end Ant
