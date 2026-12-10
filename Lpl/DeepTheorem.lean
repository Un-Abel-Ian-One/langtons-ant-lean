import Lpl.CompAnt
import Lpl.Completeness
import Lpl.Undecidable

/-!
# The deep theorem

**If the highway conjecture is true, no computable encoding of programs into ants, with
any computable readout of the highway, can answer every halting question.**

The readout is any property `R` of ants that can be read off a highway certificate by a
computable function `f`: the closure of the walk in G', the highway's direction, its
period, or anything else computable from the highway.

Proof: under the conjecture, every encoded ant has a certificate (`cert_complete`), so
searching through all candidate certificates `(T, P, m)` always stops (`Nat.rfind`).
Checking a certificate is computable (`prim_certCheck`), so "encode, search, read off"
would be an algorithm for the halting problem, which Mathlib proves impossible.

Compare `no_encoding_of_conjecture` (Part 3, round 1): there the readout was only
"the ant settles", and the encoding did not even need to be computable. Here the readout
may be anything computable, and the encoding must be computable.
-/

namespace Ant

open Primrec Ant.Comp
open Nat.Partrec (Code)

/-! ## The certificate check is computable -/

/-- The certificate check on list states, as a Boolean computation. -/
def certCheck (a b : LState) (P : ℕ) (m : ℤ) : Bool :=
  decide (0 < P) && decide (b.2.1 = a.2.1) &&
  ((List.range P).all fun i => decide (m ≤ dot (lrun i a).1 (b.1 - a.1))) &&
  (a.2.2.all fun q => !decide (m ≤ dot q (b.1 - a.1)) || decide (q + (b.1 - a.1) ∈ b.2.2)) &&
  (b.2.2.all fun r =>
    !decide (m ≤ dot (r - (b.1 - a.1)) (b.1 - a.1)) || decide (r - (b.1 - a.1) ∈ a.2.2))

/-- The certificate check for the run from `l`. -/
def lcert (l : LState) (T P : ℕ) (m : ℤ) : Bool := certCheck (lrun T l) (lrun (T + P) l) P m

theorem lrun_pos (n : ℕ) (l : LState) : (lrun n l).1 = (run n l.toState).pos := by
  rw [← toState_lrun]; rfl

/-- The Boolean check computes exactly the certificate. -/
theorem certCheck_iff (a b : LState) (P : ℕ) (m : ℤ) :
    certCheck a b P m = true ↔ CertAt a.toState b.toState P m := by
  simp only [certCheck, CertAt, LState.toState, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.mem_toFinset, ← imp_iff_not_or]
  have e : ∀ i, (lrun i a).1 = (run i ⟨a.1, a.2.1, a.2.2.toFinset⟩).pos := fun i => lrun_pos i a
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨h0, h1, fun i hi => by rw [← e]; exact h2 i hi, h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨⟨⟨⟨h0, h1⟩, fun i hi => by rw [e]; exact h2 i hi⟩, h3⟩, h4⟩

theorem lcert_iff (l : LState) (T P : ℕ) (m : ℤ) :
    lcert l T P m = true ↔ Cert l.toState T P m := by
  rw [lcert, certCheck_iff, Cert, toState_lrun, toState_lrun]

/-- **Checking a certificate is primitive recursive.** -/
theorem prim_certCheck :
    Primrec fun y : LState × LState × ℕ × ℤ => certCheck y.1 y.2.1 y.2.2.1 y.2.2.2 := by
  have hA : Primrec fun y : LState × LState × ℕ × ℤ => y.1 := fst
  have hB : Primrec fun y : LState × LState × ℕ × ℤ => y.2.1 := fst.comp snd
  have hP : Primrec fun y : LState × LState × ℕ × ℤ => y.2.2.1 := fst.comp (snd.comp snd)
  have hM : Primrec fun y : LState × LState × ℕ × ℤ => y.2.2.2 := snd.comp (snd.comp snd)
  have hV : Primrec fun y : LState × LState × ℕ × ℤ => y.2.1.1 - y.1.1 :=
    prim_posSub.comp (fst.comp hB) (fst.comp hA)
  have p0 : Primrec fun y : LState × LState × ℕ × ℤ => decide (0 < y.2.2.1) :=
    (nat_lt.comp (const 0) hP).decide
  have p1 : Primrec fun y : LState × LState × ℕ × ℤ => decide (y.2.1.2.1 = y.1.2.1) :=
    (Primrec.eq.comp (fst.comp (snd.comp hB)) (fst.comp (snd.comp hA))).decide
  have p2 : Primrec fun y : LState × LState × ℕ × ℤ =>
      (List.range y.2.2.1).all fun i => decide (y.2.2.2 ≤ dot (lrun i y.1).1 (y.2.1.1 - y.1.1)) :=
    list_all (list_range.comp hP) ((int_le.comp (hM.comp fst)
      (prim_dot.comp (fst.comp (prim_lrun.comp snd (hA.comp fst))) (hV.comp fst))).decide).to₂
  have p3 : Primrec fun y : LState × LState × ℕ × ℤ =>
      y.1.2.2.all fun q => !decide (y.2.2.2 ≤ dot q (y.2.1.1 - y.1.1)) ||
        decide (q + (y.2.1.1 - y.1.1) ∈ y.2.1.2.2) :=
    list_all (snd.comp (snd.comp hA)) (Primrec.or.comp
      (Primrec.not.comp (int_le.comp (hM.comp fst) (prim_dot.comp snd (hV.comp fst))).decide)
      (prim_mem.comp (prim_posAdd.comp snd (hV.comp fst)) (snd.comp (snd.comp (hB.comp fst))))).to₂
  have p4 : Primrec fun y : LState × LState × ℕ × ℤ =>
      y.2.1.2.2.all fun r => !decide (y.2.2.2 ≤ dot (r - (y.2.1.1 - y.1.1)) (y.2.1.1 - y.1.1)) ||
        decide (r - (y.2.1.1 - y.1.1) ∈ y.1.2.2) :=
    list_all (snd.comp (snd.comp hB)) (Primrec.or.comp
      (Primrec.not.comp (int_le.comp (hM.comp fst)
        (prim_dot.comp (prim_posSub.comp snd (hV.comp fst)) (hV.comp fst))).decide)
      (prim_mem.comp (prim_posSub.comp snd (hV.comp fst)) (snd.comp (snd.comp (hA.comp fst))))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp p0 p1) p2) p3)
    p4).of_eq fun y => rfl

theorem prim_lcert :
    Primrec fun x : LState × ℕ × ℕ × ℤ => lcert x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hl : Primrec fun x : LState × ℕ × ℕ × ℤ => x.1 := fst
  have hT : Primrec fun x : LState × ℕ × ℕ × ℤ => x.2.1 := fst.comp snd
  have hP : Primrec fun x : LState × ℕ × ℕ × ℤ => x.2.2.1 := fst.comp (snd.comp snd)
  have hm : Primrec fun x : LState × ℕ × ℕ × ℤ => x.2.2.2 := snd.comp (snd.comp snd)
  exact (prim_certCheck.comp (pair (prim_lrun.comp hT hl)
    (pair (prim_lrun.comp (nat_add.comp hT hP) hl) (pair hP hm)))).of_eq fun _ => rfl

/-! ## The deep theorem -/

/-- The `k`-th candidate certificate `(T, P, m)`: every triple appears for some `k`. -/
def candidate (k : ℕ) : ℕ × ℕ × ℤ := Denumerable.ofNat (ℕ × ℕ × ℤ) k

/-- **The deep theorem.** Assume the highway conjecture. Let `e` be a computable encoding
of programs as ants, and let `R` be any readout that can be computed (by `f`) from any
certificate of the ant's highway. Then the readout does **not** answer every halting
question correctly. -/
theorem no_computable_readout (hc : HighwayConjecture) (n : ℕ) (e : Code → LState)
    (he : Computable e) (R : State → Prop) (f : LState × (ℕ × ℕ × ℤ) → Bool)
    (hf : Computable f)
    (hR : ∀ l T P m, Cert l.toState T P m → (R l.toState ↔ f (l, (T, P, m)) = true)) :
    ¬ ∀ c, Halts n c ↔ R (e c).toState := by
  intro hwork
  -- the search predicate: "candidate `k` is a certificate for the ant encoding `c`"
  let b : Code → ℕ → Bool := fun c k =>
    lcert (e c) (candidate k).1 (candidate k).2.1 (candidate k).2.2
  have hb : Computable₂ b :=
    (prim_lcert.to_comp.comp (Computable.pair (he.comp Computable.fst)
      ((Computable.ofNat _).comp Computable.snd))).of_eq fun _ => rfl
  -- under the conjecture the search always succeeds
  have hex : ∀ c, ∃ k, b c k = true := by
    intro c
    obtain ⟨T, p, hH⟩ := hc (e c).toState
    obtain ⟨T', P, m, -, hcert⟩ := cert_complete hH
    refine ⟨Encodable.encode (T', P, m), ?_⟩
    simp only [b, candidate, Denumerable.ofNat_encode]
    exact (lcert_iff _ _ _ _).2 hcert
  classical
  -- the search is computable
  let g : Code → ℕ := fun c => Nat.find (hex c)
  have hg : Computable g := by
    refine (Partrec.rfind (p := fun c k => (b c k : Part Bool)) hb.partrec₂).of_eq_tot fun c => ?_
    refine Nat.mem_rfind.2 ⟨?_, fun hm => ?_⟩
    · simpa using Nat.find_spec (hex c)
    · simpa using Nat.find_min (hex c) hm
  -- encode, search, read off: an algorithm for the halting problem
  let d : Code → Bool := fun c => f (e c, candidate (g c))
  have hd : Computable d := hf.comp (he.pair ((Computable.ofNat _).comp hg))
  have hcorrect : ∀ c, Halts n c ↔ d c = true := by
    intro c
    have hcert : Cert (e c).toState (candidate (g c)).1 (candidate (g c)).2.1
        (candidate (g c)).2.2 := (lcert_iff _ _ _ _).1 (Nat.find_spec (hex c))
    rw [hwork c]
    exact hR _ _ _ _ hcert
  exact ComputablePred.halting_problem n
    (ComputablePred.computable_iff.2 ⟨d, hd, funext fun c => propext (hcorrect c)⟩)

end Ant
