import Lpl.Anywhere
import Mathlib.Tactic.LinearCombination

/-!
# A gadget library in normal form

For gadgets to chain, each must hand on a highway in a **standard form**:

> `IsHead g s`: on the half-plane ahead, the state `s` looks exactly like the seed moved by
> `g ∈ G`.

* `cert_move` (rotated certificates): a certificate survives any rigid motion, with its
  direction rotated and its margin adjusted. Hence `IsHead.highway`: **a head at any `g` is a
  highway forever**, with shift `rotate g.rot (-2, -2)`.
* `IsHead.move`: heads move with G. A gadget proved for heads at the identity works for heads
  at every position and orientation.
* `turn_anywhere`: from finite facts about **one** model run, a turn gadget turns a head at the
  identity into a head at `⟨r, t₀ + k • (-2, -2)⟩` at **every** distance `k`.
* `turnL_anywhere`, `turnR_anywhere`: the left turn (SW → SE) and the right turn (SW → NW).

A path through a decision tree is then a product of group elements in G, one per gadget.
-/

set_option linter.style.native false

namespace Ant

/-! ## Rotations preserve the dot product -/

theorem cs_sq_add_sn_sq : ∀ r : Heading, cs r * cs r + sn r * sn r = 1 := by decide

theorem dot_rotate (r : Heading) (p q : Pos) : dot (rotate r p) (rotate r q) = dot p q := by
  have h := cs_sq_add_sn_sq r
  simp only [dot, rotate]
  linear_combination (p.1 * q.1 + p.2 * q.2) * h

theorem dot_apply (g : Motion) (q v : Pos) :
    dot (g.apply q) (rotate g.rot v) = dot g.trans (rotate g.rot v) + dot q v := by
  rw [Motion.apply, dot_add, dot_rotate]

theorem Motion.apply_sub (g : Motion) (p q : Pos) :
    g.apply p - g.apply q = rotate g.rot (p - q) := by
  simp only [Motion.apply, rotate_sub]; abel

/-! ## Step 1: certificates survive rigid motions -/

/-- **A certificate survives any rigid motion** `g`: its shift is rotated, and its margin
moves by `⟨g.trans, rotated shift⟩`. -/
theorem cert_move {a : State} {P : ℕ} {m : ℤ} (g : Motion) (hc : CertAt a (run P a) P m) :
    CertAt (a.move g) (run P (a.move g)) P
      (m + dot g.trans (rotate g.rot ((run P a).pos - a.pos))) := by
  obtain ⟨hP, hhead, hreads, hfwd, hback⟩ := hc
  set v := (run P a).pos - a.pos with hv
  have hv' : (run P (a.move g)).pos - (a.move g).pos = rotate g.rot v := by
    rw [run_move]; exact Motion.apply_sub g _ _
  unfold CertAt
  rw [hv']
  refine ⟨hP, ?_, fun i hi => ?_, fun q' hq' hm => ?_, fun r' hr' hm => ?_⟩
  · rw [run_move]; simp only [State.move]; rw [hhead]
  · rw [run_move]; simp only [State.move]; rw [dot_apply]; have := hreads i hi; linarith
  · simp only [State.move, Finset.mem_image] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    rw [dot_apply] at hm
    have h1 := hfwd q hq (by linarith)
    rw [run_move]; simp only [State.move, Finset.mem_image]
    exact ⟨q + v, h1, by simp only [Motion.apply, rotate_add_vec]; abel⟩
  · rw [run_move] at hr'; simp only [State.move, Finset.mem_image] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    have he : g.apply r - rotate g.rot v = g.apply (r - v) := by
      simp only [Motion.apply, rotate_sub]; abel
    rw [he, dot_apply] at hm
    have h1 := hback r hr (by linarith)
    simp only [State.move, Finset.mem_image]
    exact ⟨r - v, h1, he.symm⟩

/-! ## Heads -/

/-- The seed's half-plane ahead, moved by `g`. -/
def headHalf (g : Motion) (q : Pos) : Prop :=
  dot g.trans (rotate g.rot seedShift) ≤ dot q (rotate g.rot seedShift)

instance (g : Motion) : DecidablePred (headHalf g) := fun q => by unfold headHalf; infer_instance

/-- **`s` is a head at `g`**: on the half-plane ahead it looks exactly like the seed moved by
`g`. -/
def IsHead (g : Motion) (s : State) : Prop := ShiftedCopy (headHalf g) 0 (seed.move g) s

theorem seed_move_pos (g : Motion) : (seed.move g).pos = g.trans := by
  simp [State.move, Motion.apply, seed, rotate]

theorem seed_move_shift (g : Motion) :
    (run 104 (seed.move g)).pos - (seed.move g).pos = rotate g.rot seedShift := by
  rw [run_move]; simp only [State.move]; rw [Motion.apply_sub, seed_shift']

/-- **A head at any `g` is a highway forever**, with shift `rotate g.rot (-2, -2)`. -/
theorem IsHead.highway {g : Motion} {s : State} (h : IsHead g s) :
    IsHighway s 0 104 ∧ (run 104 s).pos - s.pos = rotate g.rot seedShift := by
  have hm := cert_move g seed_certAt
  rw [seed_shift', zero_add] at hm
  have hcopy : ShiftedCopy (ahead ((run 104 (seed.move g)).pos - (seed.move g).pos)
      (dot g.trans (rotate g.rot seedShift))) 0 (seed.move g) s := by
    rw [seed_move_shift]; exact h
  have ht := cert_transfer hm hcopy
  rw [seed_move_shift] at ht
  refine ⟨cert_sound (m := dot g.trans (rotate g.rot seedShift) + dot 0 (rotate g.rot seedShift))
    ?_, ht.2⟩
  exact ht.1

/-- Moving by `h * g` is moving by `g`, then by `h`. -/
theorem State.move_mul (h g : Motion) (s : State) : s.move (h * g) = (s.move g).move h := by
  apply State.ext'
  · simp [State.move, Motion.apply_mul]
  · simp only [State.move, mul_def]; abel
  · simp only [State.move, Finset.image_image]
    congr 1; funext q; simp [Motion.apply_mul]

theorem headHalf_mul (h g : Motion) (q : Pos) :
    headHalf (h * g) (h.apply q) ↔ headHalf g q := by
  unfold headHalf
  have e1 : (h * g).trans = h.apply g.trans := rfl
  have e2 : rotate (h * g).rot seedShift = rotate h.rot (rotate g.rot seedShift) := by
    change rotate (h.rot + g.rot) seedShift = _; rw [rotate_add]
  rw [e1, e2, dot_apply, dot_apply]
  constructor <;> intro hh <;> linarith

theorem Motion.apply_inv (h : Motion) (q : Pos) : h.apply (h⁻¹.apply q) = q := by
  rw [← Motion.apply_mul, mul_inv_cancel, Motion.apply_one]

/-- **Heads move with G**: a head at `g`, moved by `h`, is a head at `h * g`. -/
theorem IsHead.move {g : Motion} {s : State} (hs : IsHead g s) (h : Motion) :
    IsHead (h * g) (s.move h) := by
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · rw [add_zero, State.move_mul]
    change h.apply s.pos = h.apply (seed.move g).pos
    rw [hs.pos, add_zero]
  · rw [State.move_mul]
    change s.heading + h.rot = (seed.move g).heading + h.rot
    rw [hs.heading]
  · rw [add_zero]
    obtain ⟨q₀, rfl⟩ : ∃ q₀, q = h.apply q₀ := ⟨h⁻¹.apply q, (Motion.apply_inv h q).symm⟩
    rw [headHalf_mul] at hq
    rw [State.move_mul, color_move, color_move]
    have := hs.agree q₀ hq
    rwa [add_zero] at this

/-- A finite test for being a head. -/
theorem isHead_of_black {g : Motion} {s : State} (hpos : s.pos = g.trans)
    (hhead : s.heading = seed.heading + g.rot)
    (h1 : ∀ q ∈ (seed.move g).black, headHalf g q → q ∈ s.black)
    (h2 : ∀ q ∈ s.black, headHalf g q → q ∈ (seed.move g).black) : IsHead g s := by
  refine ⟨by rw [add_zero, hpos, seed_move_pos], by rw [hhead]; rfl, fun q hq => ?_⟩
  rw [add_zero]
  unfold State.color
  by_cases hm : q ∈ (seed.move g).black
  · simp [hm, h1 q hm hq]
  · have : q ∉ s.black := fun hs => hm (h2 q hs hq)
    simp [hm, this]

/-! ## Step 2: turn gadgets at every distance -/

/-- The seed's old trail stays on one side of any line perpendicular to the seed's direction. -/
theorem seed_trail_bound (w : Pos) (B : ℤ) (hperp : dot seedShift w = 0)
    (hfirst : ∀ i < 104, dot (run i seed).pos w ≤ B) (hseed : ∀ q ∈ seed.black, dot q w ≤ B)
    (k : ℕ) : ∀ q ∈ (run (k * 104) seed).black, dot q w ≤ B := by
  intro q hq
  rcases black_subset _ _ q hq with h | h
  · exact hseed q h
  · obtain ⟨n, hn, rfl⟩ := mem_traj_iff.1 h
    obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 104 ∧ n = j * 104 + i :=
      ⟨n / 104, n % 104, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod' n 104).symm⟩
    rw [seed_pos, dot_add, dot_nsmul, hperp, mul_zero, add_zero]
    exact hfirst i hi

/-- **A turn gadget at every distance.** Let the switch cell be `c`. If one model run
(`seed.addBlack {c}`) stays behind the seed's starting line for `T'` steps and then is a head
at `g₀`, whose half-plane the seed's old trail never reaches, then for **every** `k` the switch
moved `k` periods along produces a head at `⟨g₀.rot, g₀.trans + k • (-2, -2)⟩`. -/
theorem turn_anywhere (c : Pos) (T' : ℕ) (g₀ : Motion)
    (hc : seedReach ≤ dot c seedShift)
    (hreads : ∀ q ∈ traj (seed.addBlack {c}) T', 0 ≤ dot q seedShift)
    (hblack : ∀ q ∈ (seed.addBlack {c}).black, 0 ≤ dot q seedShift)
    (hnf : IsHead g₀ (run T' (seed.addBlack {c})))
    (hperp : dot seedShift (rotate g₀.rot seedShift) = 0)
    (hfirst : ∀ i < 104, dot (run i seed).pos (rotate g₀.rot seedShift) <
      dot g₀.trans (rotate g₀.rot seedShift))
    (hseed : ∀ q ∈ seed.black, dot q (rotate g₀.rot seedShift) <
      dot g₀.trans (rotate g₀.rot seedShift))
    (hcside : dot c (rotate g₀.rot seedShift) < dot g₀.trans (rotate g₀.rot seedShift))
    (k : ℕ) :
    IsHead ⟨g₀.rot, g₀.trans + k • seedShift⟩
      (run (k * 104 + T') (seed.addBlack {c + k • seedShift})) := by
  set w := rotate g₀.rot seedShift with hw
  set t : Pos := k • seedShift with ht
  set M := seed.addBlack {c} with hM
  have htw : dot t w = 0 := by rw [ht, dot_nsmul, hperp, mul_zero]
  -- (A) k periods of clean road
  have hA : run (k * 104) (seed.addBlack {c + t}) = (run (k * 104) seed).addBlack {c + t} := by
    apply seed_straight
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    rw [ht, dot_add, dot_nsmul, show dot seedShift seedShift = 8 by decide]
    linarith
  set X := (run (k * 104) seed).addBlack {c + t} with hX
  -- (B, C) the real state is the model moved by `t`, behind the line and on the head's side
  let U : Pos → Prop := fun q => ahead seedShift 0 q ∨ headHalf g₀ q
  have hC : ShiftedCopy U t M X := by
    have hB : ShiftedCopy (ahead seedShift 0) t M X := (seed_periods k).addBlack c
    refine ⟨hB.pos, hB.heading, fun q hq => ?_⟩
    by_cases hW : ahead seedShift 0 q
    · exact hB.agree q hW
    · have hH : headHalf g₀ q := hq.resolve_left hW
      have h1 : q ∉ M.black := fun hm => hW (hblack q hm)
      have h2 : q + t ∉ X.black := by
        intro hm
        simp only [hX, State.addBlack, Finset.mem_union, Finset.mem_singleton] at hm
        unfold headHalf at hH
        rw [← hw] at hH
        rcases hm with hm | hm
        · have hb := seed_trail_bound w (dot g₀.trans w - 1) hperp
            (fun i hi => by have := hfirst i hi; linarith)
            (fun q hq => by have := hseed q hq; linarith) k _ hm
          rw [dot_add, htw, add_zero] at hb
          linarith
        · have hq : q = c := add_right_cancel hm
          subst hq
          linarith
      simp [State.color, h1, h2]
  -- (D) transport the collision
  have hD := (ShiftedCopy.run T' hC (fun i hi => Or.inl (hreads _ (mem_traj hi)))).2
  -- (E) the real state after the collision is the model's head, moved by `t`
  have hgk : (⟨g₀.rot, g₀.trans + t⟩ : Motion) = ⟨0, t⟩ * g₀ := by
    rw [mul_def]; simp [rotate_zero, add_comm]
  have hrun : run (k * 104 + T') (seed.addBlack {c + t}) = run T' X := by
    rw [Nat.add_comm, run_add, hA]
  rw [hrun]
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · rw [hD.pos, hnf.pos, add_zero, add_zero, seed_move_pos, seed_move_pos]
  · rw [hD.heading, hnf.heading]; rfl
  · rw [add_zero]
    have hq0 : headHalf g₀ (q - t) := by
      unfold headHalf at hq ⊢
      simp only at hq
      rw [← hw] at hq ⊢
      rw [dot_sub, htw, sub_zero]
      rw [dot_add, htw, add_zero] at hq
      exact hq
    have e1 := hD.agree (q - t) (Or.inr hq0)
    rw [sub_add_cancel] at e1
    have e2 := hnf.agree (q - t) hq0
    rw [add_zero] at e2
    rw [e1, e2, hgk, State.move_mul]
    have e3 := color_move ⟨0, t⟩ (seed.move g₀) (q - t)
    rw [show (⟨0, t⟩ : Motion).apply (q - t) = q by
      simp [Motion.apply, rotate_zero]] at e3
    exact e3.symm

/-- The left turn (SW → SE): switch cell `(-41, -43)`, head after 2599 steps. -/
def gL : Motion := ⟨3, (-35, -48)⟩
/-- The right turn (SW → NW): switch cell `(-41, -41)`, head after 7811 steps. -/
def gR : Motion := ⟨1, (-39, -22)⟩
def cellL : Pos := (-41, -43)
def cellR : Pos := (-41, -41)

theorem modelL_reads : ∀ q ∈ traj (seed.addBlack {cellL}) 2599, 0 ≤ dot q seedShift := by
  native_decide
theorem modelR_reads : ∀ q ∈ traj (seed.addBlack {cellR}) 7811, 0 ≤ dot q seedShift := by
  native_decide

theorem modelL_head : IsHead gL (run 2599 (seed.addBlack {cellL})) :=
  isHead_of_black (by native_decide) (by native_decide) (by native_decide) (by native_decide)
theorem modelR_head : IsHead gR (run 7811 (seed.addBlack {cellR})) :=
  isHead_of_black (by native_decide) (by native_decide) (by native_decide) (by native_decide)

/-- **Left turn at every distance**: for every `k`, the left-turn switch moved `k` periods
along produces a south-east head at `⟨3, (-35, -48) + k • (-2, -2)⟩`. -/
theorem turnL_anywhere (k : ℕ) :
    IsHead ⟨gL.rot, gL.trans + k • seedShift⟩
      (run (k * 104 + 2599) (seed.addBlack {cellL + k • seedShift})) :=
  turn_anywhere cellL 2599 gL (by decide) modelL_reads (by decide +kernel) modelL_head
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) k

/-- **Right turn at every distance**: for every `k`, the right-turn switch moved `k` periods
along produces a north-west head at `⟨1, (-39, -22) + k • (-2, -2)⟩`. -/
theorem turnR_anywhere (k : ℕ) :
    IsHead ⟨gR.rot, gR.trans + k • seedShift⟩
      (run (k * 104 + 7811) (seed.addBlack {cellR + k • seedShift})) :=
  turn_anywhere cellR 7811 gR (by decide) modelR_reads (by decide +kernel) modelR_head
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) k

end Ant
