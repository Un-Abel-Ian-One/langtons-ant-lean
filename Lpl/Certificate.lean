import Lpl.Highway
import Mathlib.Tactic.Linarith

/-!
# The highway certificate

`IsHighway s T p` says the bits repeat **forever**: infinitely many conditions, which no
finite simulation can check. This file gives a **finite** check that implies it.

Let `a` be the state at step `T`, let `b` be the state `p` steps later, and let
`v = b.pos - a.pos` be the shift. Write `U` for the half-plane `{q | m ≤ ⟨q, v⟩}`, the
cells "ahead" of the ant. The certificate checks:

1. `b` faces the same way as `a`;
2. during the `p` steps from `a`, the ant only reads cells in `U`;
3. on `U`, `b`'s colours are `a`'s colours shifted by `v`. `U` is infinite, but
   only finitely many cells are black, so this is a finite check.

Why it works: the locality lemma `ShiftedCopy.run` says that if `b` looks like `a`
(shifted) everywhere `a` is about to look, then `b` reads the same bits and stays a
shifted copy. Because `U + v ⊆ U` (the half-plane moves forward with the ant), the
same situation recurs every period, so by induction the bits repeat forever.

Main theorem: `cert_sound : Cert s T p m → IsHighway s T p`.
-/

namespace Ant

/-! ## Running in pieces -/

theorem run_add (m n : ℕ) (s : State) : run (m + n) s = run m (run n s) := by
  simp only [run, Function.iterate_add_apply]

theorem step_pos (s : State) : (step s).pos = s.pos + delta (s.heading + turn (bit s)) := rfl
theorem step_heading (s : State) : (step s).heading = s.heading + turn (bit s) := rfl

/-! ## Shifted copies and locality -/

/-- The dot product on ℤ². -/
def dot (q v : Pos) : ℤ := q.1 * v.1 + q.2 * v.2

/-- On the set `U`, `b` looks like `a` shifted by `v`. -/
def AgreeOn (U : Pos → Prop) (v : Pos) (a b : State) : Prop :=
  ∀ q, U q → b.color (q + v) = a.color q

/-- `b` is a copy of `a` shifted by `v`, as far as the cells in `U` are concerned. -/
structure ShiftedCopy (U : Pos → Prop) (v : Pos) (a b : State) : Prop where
  pos : b.pos = a.pos + v
  heading : b.heading = a.heading
  agree : AgreeOn U v a b

/-- **Locality, one step.** If the ant in `a` stands on a cell of `U`, then `b` reads the
same bit, and after one step `b` is still a shifted copy of `a`. -/
theorem ShiftedCopy.step {U : Pos → Prop} {v : Pos} {a b : State}
    (h : ShiftedCopy U v a b) (hU : U a.pos) :
    bit b = bit a ∧ ShiftedCopy U v (step a) (step b) := by
  have hbit : bit b = bit a := by
    simp only [bit, h.pos]
    exact h.agree _ hU
  refine ⟨hbit, ⟨?_, ?_, ?_⟩⟩
  · rw [step_pos, step_pos, hbit, h.heading, h.pos, add_right_comm]
  · rw [step_heading, step_heading, hbit, h.heading]
  · intro q hq
    by_cases hqa : q = a.pos
    · subst hqa
      rw [← h.pos, color_step_self, color_step_self]
      exact congrArg (· + 1) hbit
    · have hqb : q + v ≠ b.pos := by
        rw [h.pos]
        exact fun e => hqa (add_right_cancel e)
      rw [color_step_other _ _ hqb, color_step_other _ _ hqa]
      exact h.agree q hq

/-- **Locality, n steps.** If, during the next `n` steps, the ant in `a` only reads cells
of `U`, then `b` reads exactly the same `n` bits and ends up a shifted copy of where `a`
ends up. -/
theorem ShiftedCopy.run {U : Pos → Prop} {v : Pos} (n : ℕ) :
    ∀ {a b : State}, ShiftedCopy U v a b → (∀ i < n, U (run i a).pos) →
      bits b n = bits a n ∧ ShiftedCopy U v (run n a) (run n b) := by
  induction n with
  | zero => intro a b h _; exact ⟨rfl, h⟩
  | succ n ih =>
    intro a b h hreads
    obtain ⟨hbit, h1⟩ := h.step (hreads 0 (Nat.succ_pos n))
    obtain ⟨hbits, h2⟩ := ih h1 (fun i hi => hreads (i + 1) (by omega))
    exact ⟨by rw [bits, bits, hbit, hbits], h2⟩

/-! ## The half-plane ahead of the ant -/

/-- The cells at least `m` along the direction `v`. -/
def ahead (v : Pos) (m : ℤ) (q : Pos) : Prop := m ≤ dot q v

/-- The half-plane moves forward with the ant: `U + v ⊆ U`. -/
theorem ahead_shift {v : Pos} {m : ℤ} {q : Pos} (h : ahead v m q) : ahead v m (q + v) := by
  unfold ahead dot at *
  simp only [Prod.fst_add, Prod.snd_add]
  nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]

/-! ## The certificate -/

/-- The certificate for the states `a` and `b` (`b` is `p` steps after `a`) with margin `m`.
Every part is a finite check. -/
def CertAt (a b : State) (p : ℕ) (m : ℤ) : Prop :=
  0 < p ∧ b.heading = a.heading ∧
  (∀ i < p, m ≤ dot (run i a).pos (b.pos - a.pos)) ∧
  (∀ q ∈ a.black, m ≤ dot q (b.pos - a.pos) → q + (b.pos - a.pos) ∈ b.black) ∧
  (∀ r ∈ b.black, m ≤ dot (r - (b.pos - a.pos)) (b.pos - a.pos) →
    r - (b.pos - a.pos) ∈ a.black)

instance (a b : State) (p : ℕ) (m : ℤ) : Decidable (CertAt a b p m) := by
  unfold CertAt; infer_instance

/-- The certificate for the run from `s`, at step `T`, with period `p` and margin `m`. -/
def Cert (s : State) (T p : ℕ) (m : ℤ) : Prop := CertAt (run T s) (run (T + p) s) p m

instance (s : State) (T p : ℕ) (m : ℤ) : Decidable (Cert s T p m) := by
  unfold Cert; infer_instance

/-- The finite black-cell checks give agreement on the whole (infinite) half-plane. -/
theorem CertAt.shiftedCopy {a b : State} {p : ℕ} {m : ℤ} (h : CertAt a b p m) :
    ShiftedCopy (ahead (b.pos - a.pos) m) (b.pos - a.pos) a b := by
  obtain ⟨_, hhead, _, hfwd, hback⟩ := h
  refine ⟨by simp, hhead, ?_⟩
  intro q hq
  unfold State.color
  by_cases hqa : q ∈ a.black
  · simp [hqa, hfwd q hqa hq]
  · have hqb : q + (b.pos - a.pos) ∉ b.black := by
      intro hb
      have := hback _ hb (by simpa [ahead] using hq)
      simp only [add_sub_cancel_right] at this
      exact hqa this
    simp [hqa, hqb]

/-- Every period starts from a shifted copy of the previous one, and reads only cells
ahead. This is the induction at the heart of the certificate. -/
theorem certAt_periods {a : State} {p : ℕ} {m : ℤ} (h : CertAt a (run p a) p m) (k : ℕ) :
    ShiftedCopy (ahead ((run p a).pos - a.pos) m) ((run p a).pos - a.pos)
        (run (k * p) a) (run ((k + 1) * p) a) ∧
      ∀ i < p, ahead ((run p a).pos - a.pos) m (run i (run (k * p) a)).pos := by
  induction k with
  | zero =>
    simp only [zero_mul, zero_add, one_mul]
    exact ⟨h.shiftedCopy, fun i hi => h.2.2.1 i hi⟩
  | succ k ih =>
    obtain ⟨hc, hr⟩ := ih
    have hnext : run p (run ((k + 1) * p) a) = run ((k + 1 + 1) * p) a := by
      rw [← run_add]; congr 1; ring
    have hcur : run p (run (k * p) a) = run ((k + 1) * p) a := by
      rw [← run_add]; congr 1; ring
    obtain ⟨_, hc'⟩ := ShiftedCopy.run p hc hr
    rw [hcur, hnext] at hc'
    refine ⟨hc', fun i hi => ?_⟩
    obtain ⟨_, hci⟩ := ShiftedCopy.run i hc (fun j hj => hr j (by omega))
    rw [hci.pos]
    exact ahead_shift (hr i hi)

/-- **The certificate is sound**: if it holds, the ant really is on a highway from step
`T`, with period `p`. The bits repeat forever. -/
theorem cert_sound {s : State} {T p : ℕ} {m : ℤ} (h : Cert s T p m) : IsHighway s T p := by
  have hp : 0 < p := h.1
  set a := run T s with ha
  have hrun : run (T + p) s = run p a := by rw [ha, ← run_add, Nat.add_comm]
  have h' : CertAt a (run p a) p m := by rw [← hrun]; exact h
  -- the bits of consecutive periods agree
  have key : ∀ k i, i < p → readBit s (T + (k + 1) * p + i) = readBit s (T + k * p + i) := by
    intro k i hi
    have hb := (ShiftedCopy.run p (certAt_periods h' k).1 (certAt_periods h' k).2).1
    have e1 : run ((k + 1) * p) a = run (T + (k + 1) * p) s := by
      rw [ha, ← run_add, Nat.add_comm]
    have e2 : run (k * p) a = run (T + k * p) s := by
      rw [ha, ← run_add, Nat.add_comm]
    rw [e1, e2, bits_run, bits_run] at hb
    have := congrArg (fun l => l[i]?) hb
    simpa [List.getElem?_map, List.getElem?_range hi] using this
  refine ⟨hp, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k, i, hi, rfl⟩ : ∃ k i, i < p ∧ j = p * k + i :=
    ⟨j / p, j % p, Nat.mod_lt _ hp, (Nat.div_add_mod j p).symm⟩
  rw [show T + (p * k + i) + p = T + (k + 1) * p + i by ring,
    show T + (p * k + i) = T + k * p + i by ring]
  exact key k i hi

/-! ## Finding a certificate by computer -/

/-- The best margin `m` for given `T` and `p`: the smallest value of `⟨pos, v⟩` over the
cells read during the period. Computed only; `cert_sound` does not need to trust it. -/
def bestMargin (s : State) (T p : ℕ) : ℤ :=
  let a := run T s
  let v := (run p a).pos - a.pos
  ((List.range p).map (fun i => dot (run i a).pos v)).foldl min (dot a.pos v)

end Ant
