import Lpl.Completeness
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Interval.Finset.Nat

/-!
# Bunimovich–Troubetzkoy: the ant's path is unbounded

**`unbounded`**: from every starting state, the ant's path is unbounded: for every `R` it
eventually leaves the square `[-R, R]²`. Equivalently, it visits infinitely many cells
(`positions_infinite`). Bunimovich and Troubetzkoy (1992) proved this for Lorentz lattice
gases; for the ant it is also known as the Cohen–Kong theorem.

The proof, all in this file:

1. **Parity** (`par_run`). Every step turns by a quarter-turn and moves one cell, so
   `x + y + heading` (mod 2) never changes. Hence every visit to a given cell arrives along
   the same axis (horizontal or vertical).
2. **Suppose the path is bounded.** Then it visits finitely many cells, some infinitely often
   (`Sinf`), and after some time `N₀` only those. Take `c` in `Sinf` with the largest `x + y`.
3. **The extreme cell.** After `N₀` the ant cannot arrive at `c` from the north or east, nor
   leave it to the north or east: those cells have larger `x + y`. So it arrives moving north
   or east (always the same one, by parity) and leaves moving south or west. For a fixed
   arrival direction, only one colour of `c` turns the ant south or west.
4. **Contradiction.** So `c` has the same colour at every visit. But each visit flips it,
   and nothing else changes it between visits.

Corollary (`highway_moves`): every highway really moves. Over four periods its net
displacement is not zero.

Standard axioms only.
-/

namespace Ant

/-! ## Parity -/

/-- The parity of `x + y + heading`. -/
def par (s : State) : ZMod 2 := ((s.pos.1 + s.pos.2 : ℤ) : ZMod 2) + (s.heading.val : ZMod 2)

theorem par_key : ∀ (h : Heading) (c : Color),
    (((delta (h + turn c)).1 : ℤ) : ZMod 2) + (((delta (h + turn c)).2 : ℤ) : ZMod 2) +
      ((h + turn c).val : ZMod 2) = (h.val : ZMod 2) := by decide

theorem par_step (s : State) : par (step s) = par s := by
  have key := par_key s.heading (bit s)
  simp only [par, step_pos, step_heading, Prod.fst_add, Prod.snd_add]
  push_cast
  linear_combination key

theorem par_run (s : State) : ∀ n, par (run n s) = par s
  | 0 => rfl
  | n + 1 => by rw [run_succ', par_step, par_run s n]

/-! ## Finite facts about headings -/

/-- Arriving with `x + y` not decreasing: moving north or east. -/
theorem heading_up : ∀ h : Heading, 0 ≤ (delta h).1 + (delta h).2 → h = 0 ∨ h = 1 := by decide

/-- Leaving with `x + y` not increasing: moving south or west. -/
theorem heading_down : ∀ h : Heading, (delta h).1 + (delta h).2 ≤ 0 → h = 2 ∨ h = 3 := by decide

/-- Arriving north or east and leaving south or west fixes the colour. -/
theorem colour_forced : ∀ (h : Heading) (c : Color), (h = 0 ∨ h = 1) →
    (h + turn c = 2 ∨ h + turn c = 3) → c = if h = 0 then 1 else 0 := by decide

/-- North and east have different parities. -/
theorem heading_parity : ∀ a b : Heading, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
    (a.val : ZMod 2) = (b.val : ZMod 2) → a = b := by decide

theorem colour_ne_succ : ∀ a : Color, a ≠ a + 1 := by decide

/-! ## Steps -/

theorem pos_succ (s : State) (k : ℕ) :
    (run (k + 1) s).pos = (run k s).pos + delta (run (k + 1) s).heading := by
  rw [run_succ', step_pos, step_heading]

theorem heading_succ (s : State) (k : ℕ) :
    (run (k + 1) s).heading = (run k s).heading + turn ((run k s).color (run k s).pos) := by
  rw [run_succ', step_heading]; rfl

/-- Between two visits, a cell keeps its colour. -/
theorem color_between (s : State) (c : Pos) (n m : ℕ)
    (hgap : ∀ k, n < k → k < m → (run k s).pos ≠ c) :
    ∀ d, n + 1 + d ≤ m → (run (n + 1 + d) s).color c = (run (n + 1) s).color c
  | 0, _ => rfl
  | d + 1, hd => by
    rw [show n + 1 + (d + 1) = (n + 1 + d) + 1 by omega, run_succ',
      color_step_other _ _ (fun e => hgap (n + 1 + d) (by omega) (by omega) e.symm)]
    exact color_between s c n m hgap d (by omega)

/-! ## The theorem -/

/-- **The ant visits infinitely many cells.** -/
theorem positions_infinite (s : State) : (Set.range fun n => (run n s).pos).Infinite := by
  intro hfin
  classical
  -- cells visited infinitely often
  let V : Pos → Set ℕ := fun c => {n | (run n s).pos = c}
  let Sinf : Set Pos := {c | (V c).Infinite}
  have hSsub : Sinf ⊆ Set.range fun n => (run n s).pos := by
    intro c hc
    obtain ⟨n, hn⟩ := hc.nonempty
    exact ⟨n, hn⟩
  have hSfin : Sinf.Finite := hfin.subset hSsub
  have hcover : ∀ n, n ∈ ⋃ c ∈ Set.range (fun n => (run n s).pos), V c := fun n =>
    Set.mem_biUnion ⟨n, rfl⟩ rfl
  have hSne : Sinf.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have : (⋃ c ∈ Set.range (fun n => (run n s).pos), V c).Finite :=
      Set.Finite.biUnion hfin fun c _ => Set.not_infinite.1 fun hc => by
        rw [Set.eq_empty_iff_forall_notMem] at hne; exact hne c hc
    exact Set.infinite_univ (this.subset fun n _ => hcover n)
  -- after some time `N₀`, the ant is only on cells of `Sinf`
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ n, N₀ < n → (run n s).pos ∈ Sinf := by
    have hT : (⋃ c ∈ (Set.range fun n => (run n s).pos) \ Sinf, V c).Finite :=
      Set.Finite.biUnion (Set.Finite.sdiff hfin) fun c hc => Set.not_infinite.1 hc.2
    obtain ⟨N₀, hN⟩ := Set.Finite.bddAbove hT
    refine ⟨N₀, fun n hn => by_contra fun hns => ?_⟩
    have : n ∈ ⋃ c ∈ (Set.range fun n => (run n s).pos) \ Sinf, V c :=
      Set.mem_biUnion ⟨⟨n, rfl⟩, hns⟩ rfl
    exact absurd (hN this) (by omega)
  -- the extreme cell
  obtain ⟨c, hcS', hcmax'⟩ := Finset.exists_max_image hSfin.toFinset (fun p : Pos => p.1 + p.2)
    (by simpa using hSne)
  have hcS : c ∈ Sinf := by simpa using hcS'
  have hcmax : ∀ d ∈ Sinf, d.1 + d.2 ≤ c.1 + c.2 := fun d hd => hcmax' d (by simpa using hd)
  -- at a late visit, the arrival heading is north or east, and the colour is forced
  have visit : ∀ n, N₀ + 1 < n → (run n s).pos = c →
      ((run n s).heading = 0 ∨ (run n s).heading = 1) ∧
        (run n s).color c = if (run n s).heading = 0 then 1 else 0 := by
    intro n hn hpos
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hin := hcmax _ (hN₀ k (by omega))
    have hout := hcmax _ (hN₀ (k + 1 + 1) (by omega))
    have e1 := pos_succ s k
    have e2 := pos_succ s (k + 1)
    rw [hpos] at e1 e2
    rw [e2] at hout
    rw [e1] at hin
    simp only [Prod.fst_add, Prod.snd_add] at hin hout
    have hup := heading_up (run (k + 1) s).heading (by linarith)
    have hdown := heading_down (run (k + 1 + 1) s).heading (by linarith)
    rw [heading_succ s (k + 1), hpos] at hdown
    exact ⟨hup, colour_forced _ _ hup hdown⟩
  -- two consecutive late visits
  obtain ⟨n, hnc, hn⟩ := (show (V c).Infinite from hcS).exists_gt (N₀ + 1)
  have hnext : ∃ m, n < m ∧ (run m s).pos = c := by
    obtain ⟨m, hmc, hm⟩ := (show (V c).Infinite from hcS).exists_gt n
    exact ⟨m, hm, hmc⟩
  let m := Nat.find hnext
  have hm : n < m ∧ (run m s).pos = c := Nat.find_spec hnext
  have hgap : ∀ k, n < k → k < m → (run k s).pos ≠ c := fun k h1 h2 hk =>
    Nat.find_min hnext h2 ⟨h1, hk⟩
  obtain ⟨hupn, hcoln⟩ := visit n (by omega) hnc
  obtain ⟨hupm, hcolm⟩ := visit m (by omega) hm.2
  -- by parity, both visits arrive the same way
  have hpar : ((run n s).heading.val : ZMod 2) = ((run m s).heading.val : ZMod 2) := by
    have e := (par_run s n).trans (par_run s m).symm
    simp only [par] at e
    rw [show (run n s).pos = c from hnc, hm.2] at e
    exact add_left_cancel e
  have hsame := heading_parity _ _ hupn hupm hpar
  -- but the colour flipped in between
  have hflip : (run m s).color c = (run n s).color c + 1 := by
    have h1 := color_between s c n m hgap (m - (n + 1)) (by omega)
    rw [show n + 1 + (m - (n + 1)) = m by omega] at h1
    rw [h1, run_succ', ← hnc, color_step_self]
  rw [hcolm, hcoln, hsame] at hflip
  exact colour_ne_succ _ hflip

/-- **Bunimovich–Troubetzkoy**: the ant's path is unbounded. For every `R`, at some step the
ant is outside the square `[-R, R]²`. -/
theorem unbounded (s : State) (R : ℤ) :
    ∃ n, R < |(run n s).pos.1| ∨ R < |(run n s).pos.2| := by
  by_contra h
  push Not at h
  apply positions_infinite s
  refine (Set.Finite.prod (Set.finite_Icc (-R) R) (Set.finite_Icc (-R) R)).subset ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨h1, h2⟩ := h n
  exact ⟨abs_le.1 h1, abs_le.1 h2⟩

/-- **Every highway moves.** Over four periods (after which it faces the same way again), a
highway's net displacement is never zero, since otherwise the ant would stay in a bounded
region. -/
theorem highway_moves {s : State} {T p : ℕ} (h : IsHighway s T p) :
    (run (T + 4 * p) s).pos - (run T s).pos ≠ 0 := by
  intro hv
  apply positions_infinite s
  have hH4 : IsHighway s T (4 * p) := h.mul (by norm_num)
  have hh := h.heading_four
  have hp := h.1
  refine (Set.Finite.image (fun n => (run n s).pos) (Set.finite_lt_nat (T + 4 * p))).subset ?_
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < T + 4 * p
  · exact ⟨n, hn, rfl⟩
  · have hdm := Nat.div_add_mod' (n - T) (4 * p)
    have hlt := Nat.mod_lt (n - T) (show 0 < 4 * p by omega)
    generalize (n - T) / (4 * p) = k at hdm
    generalize (n - T) % (4 * p) = i at hdm hlt
    have hn' : n = T + k * (4 * p) + i := by
      generalize k * (4 * p) = q at hdm ⊢; omega
    refine ⟨T + i, show T + i < T + 4 * p by omega, ?_⟩
    simp only
    rw [hn', pos_periods hH4 hh k i, hv, smul_zero, add_zero]

end Ant
