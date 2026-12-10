import Lpl.Completeness
import Lpl.Seed
import Mathlib.Tactic.Abel

/-!
# Symmetry and locality: the foundations for a general checker compiler

To prove that the ant checks proofs of *any* size, we need gadgets that work wherever
they are placed. This file proves the three general facts that make that possible.

1. **The ant commutes with G** (`run_move`). The group G = ℤ² ⋊ ℤ/4 of rigid motions
   acts on grids, and moving a grid and then running the ant gives the same result as
   running the ant and then moving. G is the symmetry group of the dynamics, so a gadget
   proved correct once works in every position and orientation.
2. **Far-away cells do not matter** (`run_addBlack`). If the ant never visits the cells
   in `E` during `n` steps, adding `E` changes nothing during those steps.
3. **Straight road is safe for any distance** (`seed_straight`). For **every** `k`, the
   seed's highway crosses `k` periods of clean road, untouched by cells placed beyond it.

These combine with the locality lemma (`ShiftedCopy.run`) into **gadget transport**
(`transport`): if the real grid agrees with a gadget's model (moved by any `m ∈ G`)
wherever the model's run looks, then the real run follows the model exactly.
-/

namespace Ant

/-! ## G acts on the grid -/

/-- A rigid motion acting on a cell: rotate by `m.rot`, then translate by `m.trans`. -/
def Motion.apply (m : Motion) (q : Pos) : Pos := m.trans + rotate m.rot q

theorem rotate_neg_cancel (r : Heading) (q : Pos) : rotate (-r) (rotate r q) = q := by
  rw [← rotate_add, neg_add_cancel, rotate_zero]

theorem rotate_injective (r : Heading) : Function.Injective (rotate r) := fun p q h => by
  have := congrArg (rotate (-r)) h
  rwa [rotate_neg_cancel, rotate_neg_cancel] at this

theorem rotate_sub (r : Heading) (p q : Pos) : rotate r (p - q) = rotate r p - rotate r q := by
  rw [sub_eq_add_neg, rotate_add_vec, rotate_neg_vec, ← sub_eq_add_neg]

theorem Motion.apply_injective (m : Motion) : Function.Injective m.apply :=
  fun _ _ h => rotate_injective m.rot (add_left_cancel h)

/-- The action is compatible with the group law: moving by `m * n` is moving by `n`,
then by `m`. -/
theorem Motion.apply_mul (m n : Motion) (q : Pos) : (m * n).apply q = m.apply (n.apply q) := by
  simp only [Motion.apply, mul_def, rotate_add, rotate_add_vec, add_assoc]

theorem Motion.apply_one (q : Pos) : (1 : Motion).apply q = q := by
  simp [Motion.apply, one_def]

/-- Moving a whole state by a rigid motion: the ant, its heading and every black cell. -/
def State.move (m : Motion) (s : State) : State :=
  ⟨m.apply s.pos, s.heading + m.rot, s.black.image m.apply⟩

theorem State.ext' {a b : State} (h1 : a.pos = b.pos) (h2 : a.heading = b.heading)
    (h3 : a.black = b.black) : a = b := by
  cases a; cases b; simp_all

theorem color_move (m : Motion) (s : State) (q : Pos) :
    (s.move m).color (m.apply q) = s.color q := by
  simp [State.color, State.move, (Motion.apply_injective m).mem_finset_image]

theorem bit_move (m : Motion) (s : State) : bit (s.move m) = bit s := color_move m s s.pos

theorem step_black (s : State) :
    (step s).black = if bit s = 0 then insert s.pos s.black else s.black.erase s.pos := rfl

/-- **One step commutes with every rigid motion.** -/
theorem step_move (m : Motion) (s : State) : step (s.move m) = (step s).move m := by
  have hb := bit_move m s
  apply State.ext'
  · rw [step_pos, hb]
    simp only [State.move, step_pos, Motion.apply]
    rw [show s.heading + m.rot + turn (bit s) = m.rot + (s.heading + turn (bit s)) by abel,
      delta_add, rotate_add_vec, add_assoc]
  · rw [step_heading, hb]
    simp only [State.move, step_heading]
    abel
  · rw [step_black, hb]
    simp only [State.move, step_black]
    split_ifs
    · rw [Finset.image_insert]
    · rw [Finset.image_erase (Motion.apply_injective m)]

/-- **The ant commutes with G**: moving then running = running then moving. -/
theorem run_move (m : Motion) (n : ℕ) (s : State) : run n (s.move m) = (run n s).move m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ', ih, step_move, ← run_succ']

theorem readBit_move (m : Motion) (s : State) (n : ℕ) : readBit (s.move m) n = readBit s n := by
  simp only [readBit, run_move, bit_move]

theorem bits_move (m : Motion) (s : State) (n : ℕ) : bits (s.move m) n = bits s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [bits, bit_move, step_move, ih]

/-- Highways are preserved by every rigid motion. -/
theorem isHighway_move (m : Motion) (s : State) (T p : ℕ) :
    IsHighway (s.move m) T p ↔ IsHighway s T p := by
  simp only [IsHighway, readBit_move]

/-- A moved ant's displacements are the rotated displacements. -/
theorem shift_move (m : Motion) (s : State) (a b : ℕ) :
    (run a (s.move m)).pos - (run b (s.move m)).pos =
      rotate m.rot ((run a s).pos - (run b s).pos) := by
  rw [run_move, run_move]
  simp only [State.move, Motion.apply]
  rw [rotate_sub]
  abel

/-! ## Far-away cells do not matter -/

/-- Add extra black cells to a state. -/
def State.addBlack (s : State) (E : Finset Pos) : State := { s with black := s.black ∪ E }

theorem step_addBlack (s : State) (E : Finset Pos) (h : s.pos ∉ E) :
    step (s.addBlack E) = (step s).addBlack E := by
  have hb : bit (s.addBlack E) = bit s := by
    simp [bit, State.color, State.addBlack, h]
  apply State.ext'
  · rw [step_pos, hb]; rfl
  · rw [step_heading, hb]; rfl
  · rw [step_black, hb]
    simp only [State.addBlack, step_black]
    split_ifs
    · rw [Finset.insert_union]
    · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem h]

/-- **Cells the ant never visits do not affect it.** -/
theorem run_addBlack (n : ℕ) (s : State) (E : Finset Pos) (h : ∀ i < n, (run i s).pos ∉ E) :
    run n (s.addBlack E) = (run n s).addBlack E := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ', ih (fun i hi => h i (by omega)), step_addBlack _ _ (h n (by omega)),
      ← run_succ']

/-! ## Straight road is safe for any distance -/

/-- The seed's highway shift. -/
def seedShift : Pos := (-2, -2)

/-- The furthest the seed's ant gets along its direction during its first period. -/
def seedReach : ℤ := 20

theorem seed_heading_period : (run (0 + 104) seed).heading = (run 0 seed).heading := by
  decide +kernel

theorem seed_shift_eq : (run (0 + 104) seed).pos - (run 0 seed).pos = seedShift := by
  decide +kernel

theorem seed_first_period_reach : ∀ i < 104, dot (run i seed).pos seedShift ≤ seedReach := by
  decide +kernel

/-- Where the seed's ant is at any time: the first period's positions, shifted by whole
periods. -/
theorem seed_pos (k i : ℕ) :
    (run (k * 104 + i) seed).pos = (run i seed).pos + k • seedShift := by
  have h := pos_periods (T := 0) (R := 104) seed_highway seed_heading_period k i
  rw [seed_shift_eq] at h
  simpa using h

/-- **Straight road is safe for any distance**: for every `k`, if every extra cell lies
beyond the reach of `k` periods, the seed's ant runs `k` periods exactly as without them. -/
theorem seed_straight (k : ℕ) (E : Finset Pos)
    (hE : ∀ e ∈ E, seedReach + 8 * k ≤ dot e seedShift) :
    run (k * 104) (seed.addBlack E) = (run (k * 104) seed).addBlack E := by
  apply run_addBlack
  intro n hn he
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 104 ∧ n = j * 104 + i :=
    ⟨n / 104, n % 104, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod' n 104).symm⟩
  have hj : j < k := by
    by_contra h
    have : k ≤ j := not_lt.mp h
    nlinarith
  have h1 := hE _ he
  rw [seed_pos, dot_add, dot_nsmul] at h1
  have h2 := seed_first_period_reach i hi
  have h3 : dot seedShift seedShift = 8 := by decide
  rw [h3] at h1
  have : (j : ℤ) < k := by exact_mod_cast hj
  linarith

/-- **Highways in all four directions** from one proof: the seed, rotated by `r`
quarter-turns, is a highway with shift `rotate r (-2, -2)`. -/
theorem seed_rotated (r : Heading) :
    IsHighway (seed.move ⟨r, 0⟩) 0 104 ∧
      (run 104 (seed.move ⟨r, 0⟩)).pos - (run 0 (seed.move ⟨r, 0⟩)).pos = rotate r (-2, -2) := by
  refine ⟨(isHighway_move _ _ _ _).2 seed_highway, ?_⟩
  rw [shift_move, show (run 104 seed).pos - (run 0 seed).pos = seedShift from seed_shift_eq]
  rfl

/-! ## Gadget transport -/

/-- **Gadget transport.** Let `M` be a gadget's model and `m ∈ G` any rigid motion. If the
real state agrees with the moved model on a set `U` containing every cell the model's run
reads (moved by `m`), then the real run reads the same bits and ends in agreement with the
moved model's end state. -/
theorem transport (M : State) (N : ℕ) (m : Motion) (U : Pos → Prop) (real : State)
    (hcopy : ShiftedCopy U 0 (M.move m) real) (hreads : ∀ i < N, U (m.apply (run i M).pos)) :
    bits real N = bits M N ∧ ShiftedCopy U 0 ((run N M).move m) (run N real) := by
  have h := ShiftedCopy.run N hcopy (fun i hi => by rw [run_move]; exact hreads i hi)
  rw [bits_move, run_move] at h
  exact h

end Ant
