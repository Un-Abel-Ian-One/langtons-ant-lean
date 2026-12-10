import Lpl.Symmetry
import Lpl.Checker1

/-!
# The switch works at every distance

`switch_anywhere`: for **every** `k`, the one-bit switch from `Checker1`, moved `k` periods
further along the seed's highway, still turns the highway south-east, forever.

This is the first gadget theorem that is general rather than simulated: only one model run
(`checker1 true`) is computed; everything involving `k` is proved symbolically.

Ingredients:

1. **The road behind** (`seed_periods`): after `k` periods, seen from the half-plane ahead, the
   seed's highway is exactly the seed moved by `k • (-2, -2)`.
2. **Certificates are local** (`cert_transfer`): if a real state agrees with a model (up to a
   translation `t`) on a certificate's half-plane, the certificate holds for the real state,
   with margin shifted by `⟨t, v⟩`.
3. Gadget transport (locality), the straight-road lemma, and a bound showing that the old trail
   behind the ant never reaches the region the new south-east highway uses.

Trust: the finite facts about the single model run use `native_decide` (as in `Checker1`); the
facts about the seed's first period use the kernel. Nothing here depends on `k` being small.
-/

set_option linter.style.native false

namespace Ant

/-! ## Chaining shifted copies -/

theorem ShiftedCopy.refl (U : Pos → Prop) (a : State) : ShiftedCopy U 0 a a :=
  ⟨by simp, rfl, fun q _ => by simp⟩

theorem ShiftedCopy.trans {U : Pos → Prop} {v w : Pos} {a b c : State}
    (h1 : ShiftedCopy U v a b) (h2 : ShiftedCopy U w b c) (hU : ∀ q, U q → U (q + v)) :
    ShiftedCopy U (v + w) a c :=
  ⟨by rw [h2.pos, h1.pos, add_assoc], h2.heading.trans h1.heading,
    fun q hq => by rw [← add_assoc, h2.agree _ (hU q hq), h1.agree q hq]⟩

theorem ShiftedCopy.mono {U U' : Pos → Prop} {v : Pos} {a b : State} (h : ShiftedCopy U v a b)
    (hU : ∀ q, U' q → U q) : ShiftedCopy U' v a b :=
  ⟨h.pos, h.heading, fun q hq => h.agree q (hU q hq)⟩

/-- Adding a black cell to the model and the matching cell to the copy keeps a shifted copy. -/
theorem ShiftedCopy.addBlack {U : Pos → Prop} {t : Pos} {a b : State} (h : ShiftedCopy U t a b)
    (e : Pos) : ShiftedCopy U t (a.addBlack {e}) (b.addBlack {e + t}) := by
  refine ⟨h.pos, h.heading, fun q hq => ?_⟩
  have hm := mem_iff_of_color_eq (h.agree q hq)
  simp only [State.color, State.addBlack, Finset.mem_union, Finset.mem_singleton, add_left_inj, hm]

theorem dot_sub (p q v : Pos) : dot (p - q) v = dot p v - dot q v := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring

theorem ahead_nsmul {v : Pos} {m : ℤ} {q : Pos} (k : ℕ) (h : ahead v m q) :
    ahead v m (q + k • v) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [succ_nsmul, ← add_assoc]; exact ahead_shift ih

/-! ## Step 1: the road behind the ant -/

theorem seed_certAt : CertAt seed (run 104 seed) 104 0 := seed_cert

theorem seed_shift' : (run 104 seed).pos - seed.pos = seedShift := seed_shift_eq

/-- **After `k` periods, seen from the half-plane ahead, the seed's highway is the seed moved
`k` periods along.** -/
theorem seed_periods (k : ℕ) :
    ShiftedCopy (ahead seedShift 0) (k • seedShift) seed (run (k * 104) seed) := by
  induction k with
  | zero => rw [zero_nsmul, zero_mul]; exact ShiftedCopy.refl _ _
  | succ k ih =>
    have h := (certAt_periods seed_certAt k).1
    rw [seed_shift'] at h
    rw [succ_nsmul]
    exact ih.trans h fun q hq => ahead_nsmul k hq

/-! ## Step 2: certificates depend only on the half-plane ahead -/

/-- **Certificates transfer.** If a real state `a'` agrees with a model state `a`, shifted by
`t`, on the model certificate's half-plane, then the real state has the certificate too: same
period, same shift `v`, margin moved by `⟨t, v⟩`. -/
theorem cert_transfer {a a' : State} {P : ℕ} {m : ℤ} {t : Pos}
    (hc : CertAt a (run P a) P m)
    (hcopy : ShiftedCopy (ahead ((run P a).pos - a.pos) m) t a a') :
    CertAt a' (run P a') P (m + dot t ((run P a).pos - a.pos)) ∧
      (run P a').pos - a'.pos = (run P a).pos - a.pos := by
  obtain ⟨hP, hhead, hreads, hfwd, hback⟩ := hc
  set v := (run P a).pos - a.pos with hv
  have hrun : ∀ i ≤ P, ShiftedCopy (ahead v m) t (run i a) (run i a') := fun i hi =>
    (ShiftedCopy.run i hcopy (fun j hj => hreads j (by omega))).2
  have hb := hrun P le_rfl
  have hv' : (run P a').pos - a'.pos = v := by rw [hb.pos, hcopy.pos, hv]; abel
  refine ⟨?_, hv'⟩
  unfold CertAt
  rw [hv']
  refine ⟨hP, ?_, fun i hi => ?_, fun q' hq' hm => ?_, fun r' hr' hm => ?_⟩
  · rw [hb.heading, hcopy.heading]; exact hhead
  · rw [(hrun i hi.le).pos, dot_add]
    have := hreads i hi
    linarith
  · -- a black cell ahead in `a'` is still black one period later, shifted by `v`
    have hq : ahead v m (q' - t) := by
      unfold ahead; rw [dot_sub]; linarith
    have h1 : q' - t ∈ a.black := by
      have := mem_iff_of_color_eq (hcopy.agree _ hq)
      rw [sub_add_cancel] at this
      exact this.1 hq'
    have h2 := hfwd _ h1 hq
    have h3 := mem_iff_of_color_eq (hb.agree _ (ahead_shift hq))
    rw [show q' - t + v + t = q' + v by abel] at h3
    exact h3.2 h2
  · -- a black cell in `a'`'s successor came from one period earlier
    have hq : ahead v m (r' - t - v) := by
      unfold ahead; rw [dot_sub, dot_sub]; rw [dot_sub] at hm; linarith
    have hr : ahead v m (r' - t) := by
      have := ahead_shift hq; rwa [sub_add_cancel] at this
    have h1 : r' - t ∈ (run P a).black := by
      have := mem_iff_of_color_eq (hb.agree _ hr)
      rw [sub_add_cancel] at this
      exact this.1 hr'
    have h2 := hback _ h1 hq
    have h3 := mem_iff_of_color_eq (hcopy.agree _ hq)
    rw [show r' - t - v + t = r' - v by abel] at h3
    exact h3.2 h2

/-! ## Where the ant has been -/

/-- The cells the ant stands on during its first `n` steps. -/
def traj (s : State) : ℕ → List Pos
  | 0 => []
  | n + 1 => s.pos :: traj (step s) n

theorem mem_traj {s : State} {n i : ℕ} (hi : i < n) : (run i s).pos ∈ traj s n := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [traj, run]
    | succ i =>
      simp only [traj, List.mem_cons]
      right
      rw [run, Function.iterate_succ_apply, ← run]
      exact ih (by omega)

theorem mem_traj_iff {s : State} {n : ℕ} {q : Pos} :
    q ∈ traj s n ↔ ∃ i < n, (run i s).pos = q := by
  induction n generalizing s with
  | zero => simp [traj]
  | succ n ih =>
    simp only [traj, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨i + 1, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => left; rfl
      | succ i => right; exact ⟨i, by omega, rfl⟩

/-- Black cells are either original or somewhere the ant has stood. -/
theorem black_subset (n : ℕ) (s : State) :
    ∀ q ∈ (run n s).black, q ∈ s.black ∨ q ∈ traj s n := by
  induction n generalizing s with
  | zero => intro q hq; exact Or.inl hq
  | succ n ih =>
    intro q hq
    rw [run, Function.iterate_succ_apply, ← run] at hq
    rcases ih (step s) q hq with h | h
    · rw [step_black] at h
      split_ifs at h
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact Or.inr (by simp [traj])
        · exact Or.inl h
      · exact Or.inl (Finset.mem_of_mem_erase h)
    · exact Or.inr (by simp [traj, h])

/-! ## Step 3: the switch at any distance -/

/-- The direction of the new highway. -/
def shiftSE : Pos := (2, -2)

/-- The model: the seed with the switch at its original place (= `checker1 true`). -/
abbrev switchModel : State := seed.addBlack {switchCell}

theorem switchModel_eq : switchModel = checker1 true := rfl

/-- The model's ant never steps behind the seed's starting line during the collision. -/
theorem switchModel_reads : ∀ q ∈ traj switchModel 2598, 0 ≤ dot q seedShift := by
  native_decide

/-- The model's black cells all lie on or ahead of the seed's starting line. -/
theorem switchModel_black : ∀ q ∈ switchModel.black, 0 ≤ dot q seedShift := by
  decide +kernel

/-- The model's highway certificate and direction (from `Checker1`). -/
theorem switchModel_cert :
    CertAt (run 2598 switchModel) (run 104 (run 2598 switchModel)) 104 24 := by
  have h := checker1_true_cert
  rw [Cert, ← switchModel_eq, show 2598 + 104 = 104 + 2598 from rfl, run_add] at h
  exact h

theorem switchModel_shift :
    (run 104 (run 2598 switchModel)).pos - (run 2598 switchModel).pos = shiftSE := by
  native_decide

/-- The seed's first period stays on the near side of the south-east half-plane. -/
theorem seed_first_period_side : ∀ i < 104, dot (run i seed).pos shiftSE ≤ 14 := by
  decide +kernel

theorem seed_black_side : ∀ q ∈ seed.black, dot q shiftSE ≤ 14 := by decide +kernel

/-- The old trail behind the seed's ant never reaches the south-east half-plane. -/
theorem seed_trail_side (k : ℕ) : ∀ q ∈ (run (k * 104) seed).black, dot q shiftSE ≤ 14 := by
  intro q hq
  rcases black_subset _ _ q hq with h | h
  · exact seed_black_side q h
  · obtain ⟨n, hn, rfl⟩ := mem_traj_iff.1 h
    obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 104 ∧ n = j * 104 + i :=
      ⟨n / 104, n % 104, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod' n 104).symm⟩
    rw [seed_pos, dot_add, dot_nsmul, show dot seedShift shiftSE = 0 by decide, mul_zero, add_zero]
    exact seed_first_period_side i hi

/-- **The switch works at every distance**: for every `k`, the switch cell moved `k` periods
along the highway turns it south-east, and the ant runs away south-east forever. -/
theorem switch_anywhere (k : ℕ) :
    ∃ T, IsHighway (seed.addBlack {switchCell + k • seedShift}) T 104 ∧
      (run (T + 104) (seed.addBlack {switchCell + k • seedShift})).pos -
        (run T (seed.addBlack {switchCell + k • seedShift})).pos = shiftSE := by
  set real := seed.addBlack {switchCell + k • seedShift} with hreal
  set t : Pos := k • seedShift with ht
  -- (A) k periods of clean road
  have hA : run (k * 104) real = (run (k * 104) seed).addBlack {switchCell + t} := by
    apply seed_straight
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    rw [dot_add, dot_nsmul, show dot switchCell seedShift = 168 by decide,
      show dot seedShift seedShift = 8 by decide, show seedReach = 20 from rfl]
    linarith
  set X := (run (k * 104) seed).addBlack {switchCell + t} with hX
  -- (B) the real state is the model moved by `t`, on the half-plane behind ...
  have hB : ShiftedCopy (ahead seedShift 0) t switchModel X :=
    (seed_periods k).addBlack switchCell
  -- (C) ... and also on the south-east half-plane, where both are white
  let U : Pos → Prop := fun q => ahead seedShift 0 q ∨ ahead shiftSE 24 q
  have hC : ShiftedCopy U t switchModel X := by
    refine ⟨hB.pos, hB.heading, fun q hq => ?_⟩
    by_cases hW : ahead seedShift 0 q
    · exact hB.agree q hW
    · have hSE : ahead shiftSE 24 q := hq.resolve_left hW
      have h1 : q ∉ switchModel.black := fun hm => hW (switchModel_black q hm)
      have h2 : q + t ∉ X.black := by
        intro hm
        simp only [hX, State.addBlack, Finset.mem_union, Finset.mem_singleton] at hm
        have hdot : dot (q + t) shiftSE = dot q shiftSE := by
          rw [ht, dot_add, dot_nsmul, show dot seedShift shiftSE = 0 by decide]; ring
        unfold ahead at hSE
        rcases hm with hm | hm
        · have := seed_trail_side k _ hm; rw [hdot] at this; linarith
        · have hq : q = switchCell := add_right_cancel hm
          subst hq
          rw [show dot switchCell shiftSE = 4 by decide] at hSE
          linarith
      simp [State.color, h1, h2]
  -- (D) transport the collision
  have hD := (ShiftedCopy.run 2598 hC (fun i hi =>
    Or.inl (switchModel_reads _ (mem_traj hi)))).2
  -- (E) transfer the certificate
  have hE := cert_transfer switchModel_cert (by
    rw [switchModel_shift]; exact hD.mono fun q hq => Or.inr hq)
  rw [switchModel_shift, ht, dot_nsmul, show dot seedShift shiftSE = 0 by decide, mul_zero,
    add_zero] at hE
  -- (F) conclude for the real ant
  have hrunT : run (k * 104 + 2598) real = run 2598 X := by
    rw [Nat.add_comm, run_add, hA]
  have hrunT' : run (k * 104 + 2598 + 104) real = run 104 (run 2598 X) := by
    rw [show k * 104 + 2598 + 104 = 104 + (k * 104 + 2598) by ring, run_add 104, hrunT]
  refine ⟨k * 104 + 2598, cert_sound (by unfold Cert; rw [hrunT', hrunT]; exact hE.1), ?_⟩
  rw [hrunT', hrunT]
  exact hE.2

end Ant
