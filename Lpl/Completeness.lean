import Lpl.Certificate
import Mathlib.Data.Finset.Order

/-!
# The certificate is complete

**Every real highway eventually passes the certificate** (`cert_complete`), possibly with
its period multiplied by a small factor. So a computer that searches for certificates is
guaranteed to find one for any ant that really settles.

## The idea: a conserved difference

On a highway with period `R` (and no net turn), compare the ant at step `T + t` with
itself one period later, at step `T + R + t`. The later ant is always exactly `v` to the
side of the earlier one (`track`), so whenever one flips a cell, the other flips the
matching cell. Hence

  `D(q) = (later colour at q + v) − (earlier colour at q)`

**never changes** (`diff_const`). At the start, `D` is non-zero on only finitely many
cells (the debris).

* If `v ≠ 0`, the half-plane ahead moves forward by `|v|²` every period and eventually
  leaves all the debris behind. Then `D = 0` there, and the certificate holds.
* If `v = 0` (a bounded loop, which Bunimovich–Troubetzkoy says never happens), then
  after two periods every cell has been flipped an even number of extra times. In 𝔽₂
  that is no change at all, so the certificate holds with the whole plane.

The proof needs neither case to be ruled out, so it does **not** depend on
Bunimovich–Troubetzkoy.
-/

namespace Ant

/-! ## Small facts -/

theorem run_succ' (n : ℕ) (s : State) : run (n + 1) s = step (run n s) :=
  Function.iterate_succ_apply' _ _ _

theorem dot_add (q w v : Pos) : dot (q + w) v = dot q v + dot w v := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

theorem dot_nsmul (k : ℕ) (w v : Pos) : dot (k • w) v = k * dot w v := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul]; ring

theorem dot_zero (q : Pos) : dot q 0 = 0 := by simp [dot]

theorem dot_self_pos {v : Pos} (hv : v ≠ 0) : 0 < dot v v := by
  unfold dot
  by_contra h
  have h1 : v.1 * v.1 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]
  have h2 : v.2 * v.2 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]
  exact hv (Prod.ext (mul_self_eq_zero.1 h1) (mul_self_eq_zero.1 h2))

theorem color_eq_zero {s : State} {q : Pos} (h : q ∉ s.black) : s.color q = 0 := by
  simp [State.color, h]

theorem mem_iff_of_color_eq {a b : State} {q r : Pos} (h : b.color r = a.color q) :
    r ∈ b.black ↔ q ∈ a.black := by
  unfold State.color at h
  by_cases hq : q ∈ a.black <;> by_cases hr : r ∈ b.black <;>
    simp_all [one_ne_zero₂, one_ne_zero₂.symm]

/-! ## Highways with a longer period -/

/-- A highway with period `p` is also a highway with period `k * p`. -/
theorem IsHighway.mul {s : State} {T p : ℕ} (h : IsHighway s T p) {k : ℕ} (hk : 0 < k) :
    IsHighway s T (k * p) := by
  refine ⟨Nat.mul_pos hk h.1, fun n hn => ?_⟩
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) * p = (n + k * p) + p by ring, h.2 _ (by omega), ih]

theorem Motion.pow_rot (m : Motion) (k : ℕ) : (m ^ k).rot = k • m.rot := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, mul_def, ih, succ_nsmul]

theorem four_eq_zero_heading : (4 : Heading) = 0 := by decide

/-- After four periods any highway faces the same way again (4·r = 0 in ℤ/4). -/
theorem IsHighway.heading_four {s : State} {T p : ℕ} (h : IsHighway s T p) :
    (run (T + 4 * p) s).heading = (run T s).heading := by
  have := congrArg Prod.snd (frame_highway h 4)
  simpa [State.frame, act, Motion.pow_rot, four_eq_zero_heading] using this

/-! ## Tracking: one period later, the ant is just shifted -/

section Track

variable {s : State} {T R : ℕ}

/-- On a highway with period `R` and no net turn, the ant one period later is always
exactly `v` to the side, facing the same way. -/
theorem track (hH : IsHighway s T R) (hh : (run (T + R) s).heading = (run T s).heading)
    (t : ℕ) :
    (run (T + R + t) s).heading = (run (T + t) s).heading ∧
      (run (T + R + t) s).pos =
        (run (T + t) s).pos + ((run (T + R) s).pos - (run T s).pos) := by
  induction t with
  | zero => exact ⟨hh, by simp⟩
  | succ t ih =>
    have hbit : bit (run (T + R + t) s) = bit (run (T + t) s) := by
      have := hH.2 (T + t) (by omega)
      rwa [show T + t + R = T + R + t by omega] at this
    rw [show T + R + (t + 1) = (T + R + t) + 1 from rfl, show T + (t + 1) = (T + t) + 1 from rfl,
      run_succ', run_succ', step_heading, step_heading, step_pos, step_pos, hbit, ih.1, ih.2,
      add_right_comm]
    exact ⟨rfl, rfl⟩

/-- One step: if `y` is `v` to the side of `x`, both flip matching cells, so the
difference `y.color (q + v) - x.color q` is unchanged. -/
theorem diff_step {x y : State} {v : Pos} (h : y.pos = x.pos + v) (q : Pos) :
    (step y).color (q + v) - (step x).color q = y.color (q + v) - x.color q := by
  by_cases hq : q = x.pos
  · subst hq
    rw [← h, color_step_self, color_step_self]; ring
  · have hq' : q + v ≠ y.pos := by
      rw [h]; exact fun e => hq (add_right_cancel e)
    rw [color_step_other _ _ hq', color_step_other _ _ hq]

/-- **The conserved difference**: `D(q)` is the same at every time `t`. -/
theorem diff_const (hH : IsHighway s T R) (hh : (run (T + R) s).heading = (run T s).heading)
    (t : ℕ) (q : Pos) :
    (run (T + R + t) s).color (q + ((run (T + R) s).pos - (run T s).pos)) -
        (run (T + t) s).color q =
        (run (T + R) s).color (q + ((run (T + R) s).pos - (run T s).pos)) -
        (run T s).color q := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show T + R + (t + 1) = (T + R + t) + 1 from rfl, show T + (t + 1) = (T + t) + 1 from rfl,
      run_succ', run_succ', diff_step (track hH hh t).2, ih]

/-- After `k` periods, the ant is `k • v` further along. -/
theorem pos_periods (hH : IsHighway s T R) (hh : (run (T + R) s).heading = (run T s).heading)
    (k i : ℕ) :
    (run (T + k * R + i) s).pos =
      (run (T + i) s).pos + k • ((run (T + R) s).pos - (run T s).pos) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := (track hH hh (k * R + i)).2
    rw [show T + R + (k * R + i) = T + (k + 1) * R + i by ring,
      show T + (k * R + i) = T + k * R + i by ring, ih] at this
    rw [this, succ_nsmul, add_assoc]

end Track

/-! ## Completeness -/

theorem zmod2_cancel : ∀ a b c : Color, c - b = b - a → c = a := by decide

/-- **Bounded case** (`v = 0`): after two periods every cell is back to its original
colour, so the certificate holds with margin `0`. -/
theorem cert_of_bounded {s : State} {T R : ℕ} (hH : IsHighway s T R)
    (hh : (run (T + R) s).heading = (run T s).heading)
    (hv : (run (T + R) s).pos - (run T s).pos = 0) : Cert s T (2 * R) 0 := by
  have hR : T + 2 * R = T + R + R := by ring
  have hpos : (run (T + 2 * R) s).pos - (run T s).pos = 0 := by
    rw [hR, (track hH hh R).2, hv, add_zero, ← sub_eq_zero.1 hv, sub_self]
  have hcol : ∀ q, (run (T + 2 * R) s).color q = (run T s).color q := by
    intro q
    have h1 := diff_const hH hh R q
    rw [hv, add_zero] at h1
    rw [hR]
    exact zmod2_cancel _ _ _ h1
  unfold Cert CertAt
  rw [hpos]
  refine ⟨by have := hH.1; omega, by rw [hR, (track hH hh R).1, hh], fun i _ => by rw [dot_zero],
    fun q hq _ => ?_, fun r hr _ => ?_⟩
  · rw [add_zero, mem_iff_of_color_eq (hcol q)]; exact hq
  · rw [sub_zero]; exact (mem_iff_of_color_eq (hcol r)).1 hr

/-- **Moving case** (`v ≠ 0`): after enough periods all the debris is behind the
half-plane, and the certificate holds. -/
theorem cert_of_moving {s : State} {T R : ℕ} (hH : IsHighway s T R)
    (hh : (run (T + R) s).heading = (run T s).heading)
    (hv : (run (T + R) s).pos - (run T s).pos ≠ 0) : ∃ K m, Cert s (T + K * R) R m := by
  set v := (run (T + R) s).pos - (run T s).pos with hvdef
  -- an upper bound `B` for the debris, a lower bound `m₀` for the first period's cells
  obtain ⟨B, hB⟩ := ((run T s).black.image (fun q => dot q v) ∪
    (run (T + R) s).black.image (fun r => dot (r - v) v)).exists_le
  obtain ⟨m₀, hm₀⟩ :=
    ((Finset.range R).image (fun i => dot (run (T + i) s).pos v)).exists_ge
  have hvv : 1 ≤ dot v v := dot_self_pos hv
  set K := (B - m₀ + 1).toNat with hK
  refine ⟨K, m₀ + K * dot v v, ?_⟩
  have hKbig : B < m₀ + K * dot v v := by
    have : (B - m₀ + 1 : ℤ) ≤ K := Int.self_le_toNat _
    nlinarith
  -- the two states compared by the certificate
  have hb : run (T + K * R + R) s = run (T + R + K * R) s := by rw [Nat.add_right_comm]
  have hshift : (run (T + K * R + R) s).pos - (run (T + K * R) s).pos = v := by
    rw [hb, (track hH hh (K * R)).2, add_sub_cancel_left]
  -- on the half-plane, colours agree
  have hagree : ∀ q, m₀ + K * dot v v ≤ dot q v →
      (run (T + K * R + R) s).color (q + v) = (run (T + K * R) s).color q := by
    intro q hq
    have hD := diff_const hH hh (K * R) q
    rw [← hvdef, ← hb] at hD
    have h0 : (run T s).color q = 0 := color_eq_zero fun hm => by
      have := hB _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)); omega
    have h1 : (run (T + R) s).color (q + v) = 0 := color_eq_zero fun hm => by
      have := hB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
      simp only [add_sub_cancel_right] at this; omega
    rw [h0, h1, sub_zero] at hD
    exact sub_eq_zero.1 hD
  unfold Cert CertAt
  rw [hshift]
  refine ⟨hH.1, ?_, fun i hi => ?_, fun q hq hqm => ?_, fun r hr hrm => ?_⟩
  · rw [hb, (track hH hh (K * R)).1]
  · rw [← run_add, show i + (T + K * R) = T + K * R + i by ring, pos_periods hH hh, dot_add,
      dot_nsmul]
    have := hm₀ _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
    linarith
  · rw [mem_iff_of_color_eq (hagree q hqm)]; exact hq
  · have := hagree (r - v) hrm
    rw [sub_add_cancel] at this
    exact (mem_iff_of_color_eq this).1 hr

/-- **The certificate is complete**: every highway eventually passes it. -/
theorem cert_complete {s : State} {T p : ℕ} (h : IsHighway s T p) :
    ∃ T' P m, T ≤ T' ∧ Cert s T' P m := by
  have h4 := h.mul (k := 4) (by norm_num)
  have hh := h.heading_four
  by_cases hv : (run (T + 4 * p) s).pos - (run T s).pos = 0
  · exact ⟨T, 2 * (4 * p), 0, le_rfl, cert_of_bounded h4 hh hv⟩
  · obtain ⟨K, m, hc⟩ := cert_of_moving h4 hh hv
    exact ⟨T + K * (4 * p), 4 * p, m, by omega, hc⟩

/-- **Settling = having a certificate.** Together with `cert_sound`: an ant reaches a
highway exactly when some certificate holds. -/
theorem hasHighway_iff_cert (s : State) :
    (∃ T p, IsHighway s T p) ↔ ∃ T P m, Cert s T P m := by
  constructor
  · rintro ⟨T, p, h⟩
    obtain ⟨T', P, m, -, hc⟩ := cert_complete h
    exact ⟨T', P, m, hc⟩
  · rintro ⟨T, P, m, hc⟩
    exact ⟨T, P, cert_sound hc⟩

end Ant
