import Lpl.PathThm

/-!
# The highway conjecture as "every ant becomes a head"

A **head** at `g ∈ G` (`IsHead g s`, `Lpl/Gadgets.lean`) is a state that, on the half-plane
ahead of the ant, looks exactly like the seed moved by `g`. It is how every checker in this
project ends: the verdict is the direction `g` points. `IsHead.highway` says a head is on the
classic period-104 highway forever.

This file proves the converse. **An ant settles onto the classic highway if and only if it
eventually becomes a head** (`isHead_iff_classic`). "The classic highway" means: a period-104
highway whose word, read from some step, is the seed's word (the word of the highway that
appears from a blank grid).

The idea for the hard direction (`isHead_of_classic`): put a copy of the seed, moved by `g`, in
the same position and heading as the ant. Both are highways with the same word, so they read
the same bits forever (`readBit_eq_of_word`) and walk side by side, flipping the same cells. So
the difference of their grids never changes (`twin_run`). After enough periods both ants are
past every cell that was black at the start, where that difference is zero, so on the
half-plane ahead the ant's grid equals the moved seed's grid: a head.

Consequence (`classicHC_iff_heads`): the highway conjecture in its classic form (every finite
configuration ends on the classic highway) is **equivalent** to: every finite configuration
eventually becomes a head, that is, ends the way the checkers end. This restates the
conjecture; it does not prove it.

Standard axioms only.
-/

namespace Ant

theorem State.addBlack_empty (s : State) : s.addBlack ∅ = s := by
  cases s; simp [State.addBlack]

/-- The seed moved by `g`, after `k` periods, is a head at `g * ⟨0, k • seedShift⟩`. -/
theorem seed_move_periods (g : Motion) (k : ℕ) :
    IsHead (g * ⟨0, k • seedShift⟩) (run (k * 104) (seed.move g)) := by
  have h0 : IsHeadE 1 ∅ seed := by
    unfold IsHeadE; rw [State.move_one, State.addBlack_empty]; exact ShiftedCopy.refl _ _
  have h1 := straightE k h0 (fun i _ => by simp)
  unfold IsHeadE at h1
  rw [State.addBlack_empty] at h1
  have h2 := IsHead.move h1 g
  rwa [← run_move] at h2

/-- A highway from step `T` is a highway from step `0` of the state at step `T`. -/
theorem IsHighway.run_start {s : State} {T p : ℕ} (h : IsHighway s T p) :
    IsHighway (run T s) 0 p := by
  refine ⟨h.1, fun n _ => ?_⟩
  have := h.2 (n + T) (by omega)
  simp only [readBit] at this ⊢
  rw [← run_add, ← run_add, show n + p + T = n + T + p by omega]
  exact this

/-- **Two highways with the same word read the same bits forever.** -/
theorem readBit_eq_of_word {a b : State} {p : ℕ} (ha : IsHighway a 0 p) (hb : IsHighway b 0 p)
    (hw : bits a p = bits b p) : ∀ n, readBit a n = readBit b n := by
  have hfirst : ∀ i ∈ List.range p, readBit a (0 + i) = readBit b (0 + i) := by
    have e1 := bits_run a p 0
    have e2 := bits_run b p 0
    rw [show run 0 a = a from rfl] at e1
    rw [show run 0 b = b from rfl] at e2
    rw [e1, e2] at hw
    exact List.map_inj_left.1 hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < p
    · have := hfirst n (List.mem_range.2 hn)
      simpa using this
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
      rw [show p + m = m + p by omega, ha.2 m (Nat.zero_le _), hb.2 m (Nat.zero_le _)]
      exact ih m (by have := ha.1; omega)

/-- **Twins.** Two ants at the same place, facing the same way and reading the same bits, stay
together, and the difference of their grids never changes. -/
theorem twin_run {a b : State} (hp : a.pos = b.pos) (hh : a.heading = b.heading)
    (hbits : ∀ i, readBit a i = readBit b i) (n : ℕ) :
    (run n a).pos = (run n b).pos ∧ (run n a).heading = (run n b).heading ∧
      ∀ q, (run n b).color q - (run n a).color q = b.color q - a.color q := by
  induction n with
  | zero => exact ⟨hp, hh, fun q => rfl⟩
  | succ n ih =>
    obtain ⟨ip, ih', ic⟩ := ih
    have hb : bit (run n a) = bit (run n b) := hbits n
    rw [run_succ', run_succ']
    refine ⟨?_, ?_, fun q => ?_⟩
    · rw [step_pos, step_pos, hb, ip, ih']
    · rw [step_heading, step_heading, hb, ih']
    · have := diff_step (x := run n a) (y := run n b) (v := 0) (by rw [add_zero, ip]) q
      rw [add_zero] at this
      rw [this, ic]

/-- A finite set of cells has a bound for any integer function. -/
theorem finset_bound (S : Finset Pos) (f : Pos → ℤ) : ∃ B : ℕ, ∀ q ∈ S, f q < B := by
  refine Finset.induction_on S ⟨0, by simp⟩ ?_
  intro a S _ ih
  obtain ⟨B, hB⟩ := ih
  refine ⟨B + (f a).toNat + 1, fun q hq => ?_⟩
  rcases Finset.mem_insert.1 hq with rfl | hq
  · omega
  · have := hB q hq; omega

theorem seed_black_reach : ∀ c ∈ seed.black, dot c seedShift ≤ 12 := by decide +kernel

/-- **The hard direction.** An ant on a period-104 highway whose word is the seed's word
eventually becomes a head. -/
theorem isHead_of_classic {s : State} {T : ℕ} (hH : IsHighway s T 104)
    (hw : bits (run T s) 104 = bits seed 104) : ∃ t g, IsHead g (run t s) := by
  -- the ant at step `T`, and the seed moved to the same position and heading
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = run T s := ⟨_, rfl⟩
  rw [← hx0] at hw
  let g' : Motion := ⟨x0.heading - seed.heading, x0.pos⟩
  have hy0pos : (seed.move g').pos = x0.pos := seed_move_pos g'
  have hy0head : (seed.move g').heading = x0.heading := by
    change seed.heading + (x0.heading - seed.heading) = x0.heading
    abel
  have hxH : IsHighway x0 0 104 := hx0 ▸ hH.run_start
  have hyH : IsHighway (seed.move g') 0 104 :=
    (IsHead.highway (g := g') (ShiftedCopy.refl _ _)).1
  have hwy : bits x0 104 = bits (seed.move g') 104 := by rw [bits_move, hw]
  have hread := readBit_eq_of_word hxH hyH hwy
  -- the direction of travel, and how far ahead the starting black cells reach
  have hvv : dot (rotate g'.rot seedShift) (rotate g'.rot seedShift) = 8 := by
    rw [dot_rotate]; decide
  obtain ⟨B, hB⟩ := finset_bound x0.black
    (fun q => dot q (rotate g'.rot seedShift) - dot x0.pos (rotate g'.rot seedShift))
  -- after `K` periods, everything that was black is behind both ants
  refine ⟨T + (B + 2) * 104, g' * ⟨0, (B + 2) • seedShift⟩, ?_⟩
  rw [show T + (B + 2) * 104 = (B + 2) * 104 + T by ring, run_add, ← hx0]
  have hY := seed_move_periods g' (B + 2)
  obtain ⟨tp, th, tc⟩ := twin_run hy0pos.symm hy0head.symm hread ((B + 2) * 104)
  have hXY : ShiftedCopy (headHalf (g' * ⟨0, (B + 2) • seedShift⟩)) 0
      (run ((B + 2) * 104) (seed.move g')) (run ((B + 2) * 104) x0) := by
    refine ⟨by rw [tp, add_zero], th, fun q hq => ?_⟩
    rw [add_zero]
    -- `q` is far ahead of where both ants started
    have hfar : dot x0.pos (rotate g'.rot seedShift) + 8 * ((B : ℤ) + 2) ≤
        dot q (rotate g'.rot seedShift) := by
      unfold headHalf at hq
      have e1 : (g' * ⟨0, (B + 2) • seedShift⟩).trans = g'.apply ((B + 2) • seedShift) := rfl
      have e2 : rotate (g' * ⟨0, (B + 2) • seedShift⟩).rot seedShift =
          rotate g'.rot seedShift := by
        change rotate (g'.rot + 0) seedShift = _; rw [add_zero]
      rw [e1, e2, dot_apply, dot_nsmul, show dot seedShift seedShift = 8 by decide] at hq
      have : g'.trans = x0.pos := rfl
      rw [this] at hq
      push_cast at hq
      linarith
    have hx : x0.color q = 0 := color_eq_zero fun hm => by
      have := hB q hm
      omega
    have hy : (seed.move g').color q = 0 := color_eq_zero fun hm => by
      simp only [State.move, Finset.mem_image] at hm
      obtain ⟨c, hc, rfl⟩ := hm
      have h1 := seed_black_reach c hc
      rw [dot_apply] at hfar
      have : g'.trans = x0.pos := rfl
      rw [this] at hfar
      omega
    have := tc q
    rw [hx, hy, sub_zero] at this
    exact (sub_eq_zero.1 this).symm
  have := hY.trans hXY (fun q hq => by rwa [add_zero])
  rwa [add_zero] at this

/-- **The easy direction.** A head is on the classic highway: period 104, with the seed's word. -/
theorem classic_of_isHead {s : State} {t : ℕ} {g : Motion} (h : IsHead g (run t s)) :
    IsHighway s t 104 ∧ bits (run t s) 104 = bits seed 104 := by
  refine ⟨?_, ?_⟩
  · simpa using IsHighway.of_run (m := t) (T := 0) (IsHead.highway h).1
  · have hreads : ∀ i < 104, headHalf g (run i (seed.move g)).pos := by
      intro i _
      rw [run_move]
      change headHalf g (g.apply (run i seed).pos)
      unfold headHalf
      rw [dot_apply]
      have := seed_ahead i
      linarith
    rw [(ShiftedCopy.run 104 h hreads).1, bits_move]

/-- **An ant reaches the classic highway if and only if it eventually becomes a head.** -/
theorem isHead_iff_classic (s : State) :
    (∃ t g, IsHead g (run t s)) ↔ ∃ T, IsHighway s T 104 ∧ bits (run T s) 104 = bits seed 104 :=
  ⟨fun ⟨_, _, h⟩ => ⟨_, classic_of_isHead h⟩, fun ⟨_, hH, hw⟩ => isHead_of_classic hH hw⟩

/-- The highway conjecture, classic form: every finite configuration (any position, heading
and finite set of black cells) ends on the classic highway. -/
def ClassicHC : Prop :=
  ∀ s : State, ∃ T, IsHighway s T 104 ∧ bits (run T s) 104 = bits seed 104

/-- **The classic highway conjecture holds if and only if every ant eventually becomes a
head**: every finite configuration ends the way the checkers end, at some `g ∈ G`. -/
theorem classicHC_iff_heads : ClassicHC ↔ ∀ s : State, ∃ t g, IsHead g (run t s) :=
  forall_congr' fun s => (isHead_iff_classic s).symm

end Ant
