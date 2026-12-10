import Lpl.Gadgets

/-!
# Heads with extra cells: the building blocks of paths through a decision tree

In a real layout, the half-plane ahead of a head contains not only the seed's pattern but
also **extra cells**: switch cells for later on this path, and cells belonging to other
branches. `IsHeadE g E s` says: on the half-plane ahead, `s` looks like the seed moved by `g`,
plus the extra black cells `E`.

* `IsHeadE.move`: heads with extras move with G.
* `straightE`: `k` periods of road, provided the extras avoid the road.
* `turnE`: a turn gadget, provided the extras avoid the collision and nothing behind the
  input line lies in the output half-plane.
* `IsHeadE.highway`: if the extras avoid the final highway's road forever, the ant runs away
  forever in direction `rotate g.rot (-2, -2)`.
-/

namespace Ant

/-! ## Basic facts -/

theorem State.move_one (s : State) : s.move 1 = s := by
  apply State.ext'
  · simp [State.move, Motion.apply_one]
  · simp [State.move, one_def]
  · simp only [State.move, show Motion.apply 1 = id from funext Motion.apply_one, Finset.image_id]

theorem color_addBlack (s : State) (E : Finset Pos) (q : Pos) :
    (s.addBlack E).color q = if q ∈ E then 1 else s.color q := by
  unfold State.color State.addBlack
  by_cases h1 : q ∈ E <;> by_cases h2 : q ∈ s.black <;> simp [h1, h2]

@[simp] theorem State.addBlack_pos (s : State) (E : Finset Pos) : (s.addBlack E).pos = s.pos :=
  rfl
@[simp] theorem State.addBlack_heading (s : State) (E : Finset Pos) :
    (s.addBlack E).heading = s.heading := rfl

theorem State.addBlack_move (s : State) (E : Finset Pos) (h : Motion) :
    (s.addBlack E).move h = (s.move h).addBlack (E.image h.apply) := by
  apply State.ext' <;> simp [State.move, State.addBlack, Finset.image_union]

theorem headHalf_one (q : Pos) : headHalf 1 q ↔ 0 ≤ dot q seedShift := by
  simp [headHalf, one_def, rotate_zero, dot]

theorem seed_first_period_ge : ∀ i < 104, 0 ≤ dot (run i seed).pos seedShift := by
  decide +kernel

/-- The seed's ant never steps behind its starting line. -/
theorem seed_ahead (n : ℕ) : 0 ≤ dot (run n seed).pos seedShift := by
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 104 ∧ n = j * 104 + i :=
    ⟨n / 104, n % 104, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod' n 104).symm⟩
  rw [seed_pos, dot_add, dot_nsmul, show dot seedShift seedShift = 8 by decide]
  have := seed_first_period_ge i hi
  positivity

/-! ## Heads with extra cells -/

/-- **Head at `g` with extra cells `E`.** -/
def IsHeadE (g : Motion) (E : Finset Pos) (s : State) : Prop :=
  ShiftedCopy (headHalf g) 0 ((seed.move g).addBlack E) s

/-- Heads with extras move with G. -/
theorem IsHeadE.move {g : Motion} {E : Finset Pos} {s : State} (hs : IsHeadE g E s)
    (h : Motion) : IsHeadE (h * g) (E.image h.apply) (s.move h) := by
  unfold IsHeadE at hs ⊢
  rw [State.move_mul, ← State.addBlack_move]
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · change h.apply s.pos = h.apply ((seed.move g).addBlack E).pos + 0
    rw [hs.pos, add_zero, add_zero]
  · change s.heading + h.rot = ((seed.move g).addBlack E).heading + h.rot
    rw [hs.heading]
  · rw [add_zero]
    obtain ⟨q₀, rfl⟩ : ∃ q₀, q = h.apply q₀ := ⟨h⁻¹.apply q, (Motion.apply_inv h q).symm⟩
    rw [headHalf_mul] at hq
    rw [color_move, color_move]
    have := hs.agree q₀ hq
    rwa [add_zero] at this

/-! ## Straight road with extras -/

/-- **Straight road with extras**: a head at the identity runs `k` periods and becomes a head
`k` periods along, provided the extra cells are not on the seed's road. -/
theorem straightE (k : ℕ) {E : Finset Pos} {s : State} (hs : IsHeadE 1 E s)
    (hE : ∀ i < k * 104, (run i seed).pos ∉ E) :
    IsHeadE ⟨0, k • seedShift⟩ E (run (k * 104) s) := by
  unfold IsHeadE at hs
  rw [State.move_one] at hs
  have hrunA : ∀ n ≤ k * 104, run n (seed.addBlack E) = (run n seed).addBlack E :=
    fun n hn => run_addBlack n seed E (fun i hi => hE i (by omega))
  have hT := (ShiftedCopy.run (k * 104) hs (fun i hi => by
    rw [hrunA i hi.le]; exact (headHalf_one _).2 (seed_ahead i))).2
  rw [hrunA _ le_rfl] at hT
  have hP := seed_periods k
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · rw [hT.pos, add_zero, add_zero]
    change (run (k * 104) seed).pos = (seed.move ⟨0, k • seedShift⟩).pos
    rw [hP.pos, seed_move_pos]
    exact zero_add _
  · rw [hT.heading]
    change (run (k * 104) seed).heading = seed.heading + 0
    rw [hP.heading, add_zero]
  · rw [add_zero]
    have hdot : 8 * (k : ℤ) ≤ dot q seedShift := by
      unfold headHalf at hq
      simp only [rotate_zero, dot_nsmul, show dot seedShift seedShift = 8 by decide] at hq
      linarith
    have h1 : headHalf 1 q := (headHalf_one q).2 (by
      have : (0 : ℤ) ≤ 8 * k := by positivity
      linarith)
    have e1 := hT.agree q h1
    rw [add_zero] at e1
    rw [e1, color_addBlack, color_addBlack]
    by_cases hqE : q ∈ E
    · simp only [hqE, ite_true]
    simp only [hqE, ite_false]
    have hq0 : ahead seedShift 0 (q - k • seedShift) := by
      unfold ahead
      rw [dot_sub, dot_nsmul, show dot seedShift seedShift = 8 by decide]
      linarith
    have e2 := hP.agree _ hq0
    rw [sub_add_cancel] at e2
    rw [e2]
    have e3 := color_move ⟨0, k • seedShift⟩ seed (q - k • seedShift)
    rw [show (⟨0, k • seedShift⟩ : Motion).apply (q - k • seedShift) = q by
      simp [Motion.apply, rotate_zero]] at e3
    exact e3.symm

/-! ## A turn with extras -/

/-- **A turn gadget with extras**, at the identity. The switch cell `c` is black; the other
extra cells `E` lie ahead and are not visited during the collision; and nothing behind the
input line lies in the output half-plane. Then after `T'` steps there is a head at `g₀`, still
carrying the extras `E`. -/
theorem turnE (c : Pos) (T' : ℕ) (g₀ : Motion) {E : Finset Pos} {s : State}
    (hs : IsHeadE 1 (insert c E) s)
    (hreads : ∀ q ∈ traj (seed.addBlack {c}) T', 0 ≤ dot q seedShift)
    (hblack : ∀ q ∈ (seed.addBlack {c}).black, 0 ≤ dot q seedShift)
    (hnf : IsHead g₀ (run T' (seed.addBlack {c})))
    (hEreads : ∀ i < T', (run i (seed.addBlack {c})).pos ∉ E)
    (hE1 : ∀ e ∈ E, headHalf 1 e)
    (hpast : ∀ q ∈ s.black, ¬ headHalf 1 q → ¬ headHalf g₀ q) :
    IsHeadE g₀ E (run T' s) := by
  -- the real state agrees with `(seed + c) + E` on the half-plane ahead
  have hsA : ShiftedCopy (headHalf 1) 0 ((seed.addBlack {c}).addBlack E) s := by
    unfold IsHeadE at hs
    rw [State.move_one] at hs
    refine ⟨?_, ?_, fun q hq => ?_⟩
    · rw [hs.pos]; simp only [State.addBlack_pos]
    · rw [hs.heading]; simp only [State.addBlack_heading]
    · rw [hs.agree q hq, color_addBlack, color_addBlack, color_addBlack]
      by_cases h1 : q ∈ E <;> by_cases h2 : q = c <;> simp [h1, h2]
  let U : Pos → Prop := fun q => headHalf 1 q ∨ headHalf g₀ q
  have hC : ShiftedCopy U 0 ((seed.addBlack {c}).addBlack E) s := by
    refine ⟨hsA.pos, hsA.heading, fun q hq => ?_⟩
    by_cases h1 : headHalf 1 q
    · exact hsA.agree q h1
    · have h2 : headHalf g₀ q := hq.resolve_left h1
      have hA0 : q ∉ ((seed.addBlack {c}).addBlack E).black := by
        intro hm
        simp only [State.addBlack, Finset.mem_union] at hm
        rcases hm with hm | hm
        · exact h1 ((headHalf_one q).2 (hblack q (by simpa [State.addBlack, or_comm] using hm)))
        · exact h1 (hE1 q hm)
      have hs0 : q ∉ s.black := fun hm => hpast q hm h1 h2
      rw [add_zero]
      simp only [State.color, hA0, hs0, ite_false]
  have hrunA : ∀ n ≤ T',
      run n ((seed.addBlack {c}).addBlack E) = (run n (seed.addBlack {c})).addBlack E :=
    fun n hn => run_addBlack n _ E (fun i hi => hEreads i (by omega))
  have hT := (ShiftedCopy.run T' hC (fun i hi => by
    rw [hrunA i hi.le]
    exact Or.inl ((headHalf_one _).2 (hreads _ (mem_traj hi))))).2
  rw [hrunA _ le_rfl] at hT
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · rw [hT.pos, add_zero, add_zero, State.addBlack_pos, State.addBlack_pos, hnf.pos, add_zero]
  · rw [hT.heading, State.addBlack_heading, State.addBlack_heading, hnf.heading]
  · rw [add_zero]
    have e1 := hT.agree q (Or.inr hq)
    rw [add_zero] at e1
    rw [e1, color_addBlack, color_addBlack]
    by_cases hqE : q ∈ E
    · simp only [hqE, ite_true]
    simp only [hqE, ite_false]
    have e2 := hnf.agree q hq
    rwa [add_zero] at e2

/-! ## The final highway -/

/-- **The final highway with extras.** If the extras are never on the (moved) seed's road and
are not part of its pattern, a head at `g` with extras runs away forever in direction
`rotate g.rot (-2, -2)`. -/
theorem IsHeadE.highway {g : Motion} {E : Finset Pos} {s : State} (hs : IsHeadE g E s)
    (hroad : ∀ n, g.apply (run n seed).pos ∉ E)
    (hdis : ∀ e ∈ E, e ∉ (seed.move g).black) :
    IsHighway s 0 104 ∧ (run 104 s).pos - s.pos = rotate g.rot seedShift := by
  -- remove the extras: what is left is a plain head
  set t : State := ⟨s.pos, s.heading, s.black.filter (· ∉ E)⟩ with ht
  set E' := s.black.filter (· ∈ E) with hE'
  have hsplit : s = t.addBlack E' := by
    apply State.ext'
    · rfl
    · rfl
    · ext q; simp only [ht, hE', State.addBlack, Finset.mem_union, Finset.mem_filter]; tauto
  have htHead : IsHead g t := by
    refine ⟨hs.pos, hs.heading, fun q hq => ?_⟩
    have e := hs.agree q hq
    rw [add_zero] at e ⊢
    by_cases hqE : q ∈ E
    · have h1 : q ∉ (seed.move g).black := hdis q hqE
      simp [State.color, ht, hqE, h1]
    · rw [color_addBlack] at e
      simp only [hqE, ite_false] at e
      simp only [State.color, ht, Finset.mem_filter, hqE, not_false_eq_true, and_true] at e ⊢
      exact e
  -- the plain head's ant walks the moved seed's road
  have hreadsAll : ∀ n, headHalf g ((run n (seed.move g)).pos) := by
    intro n
    rw [run_move, show (State.move g (run n seed)).pos = g.apply (run n seed).pos from rfl]
    have := (headHalf_mul g 1 (run n seed).pos).2 ((headHalf_one _).2 (seed_ahead n))
    rwa [mul_one] at this
  have hposT : ∀ n, (run n t).pos = g.apply (run n seed).pos := by
    intro n
    have h := (ShiftedCopy.run n htHead (fun i _ => hreadsAll i)).2
    rw [h.pos, add_zero, run_move]; rfl
  have hrun : ∀ n, run n s = (run n t).addBlack E' := by
    intro n
    rw [hsplit]
    apply run_addBlack
    intro i _ hm
    rw [hposT] at hm
    exact hroad i (Finset.mem_filter.1 hm).2
  obtain ⟨hH, hshift⟩ := htHead.highway
  refine ⟨⟨hH.1, fun n hn => ?_⟩, ?_⟩
  · have hb : ∀ m, readBit s m = readBit t m := by
      intro m
      simp only [readBit, bit, hrun m, State.color, State.addBlack, Finset.mem_union]
      have : (run m t).pos ∉ E' := fun hm => hroad m (by
        rw [← hposT]; exact (Finset.mem_filter.1 hm).2)
      simp [this]
    rw [hb, hb]
    exact hH.2 n hn
  · rw [hrun 104]
    exact hshift

end Ant
