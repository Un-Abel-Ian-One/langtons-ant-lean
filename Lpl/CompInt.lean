import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Tactic.Ring

/-!
# Integer arithmetic is primitive recursive

Mathlib can encode integers as natural numbers, but it does not prove that `+`, `-`, `*`
and `≤` on `ℤ` are computable. We prove it here: write `z = z⁺ − z⁻` with `z⁺, z⁻ : ℕ`,
and do the arithmetic on the natural-number pairs, where Mathlib already has the facts.
-/

namespace Ant.Comp

open Primrec Encodable

/-- ℤ and ℕ ⊕ ℕ have the same encoding, so converting between them is primitive recursive. -/
theorem int_toSum : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => by cases z <;> rfl)

theorem int_ofSum : Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun x => by rcases x with n | n <;> rfl)

/-- `z ↦ (z⁺, z⁻)`. -/
def posNeg (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

/-- `(a, b) ↦ a − b`. -/
def fromPair (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

theorem posNeg_spec (z : ℤ) : ((posNeg z).1 : ℤ) - (posNeg z).2 = z := by
  simp only [posNeg]; omega

theorem int_posNeg : Primrec posNeg :=
  (sumCasesOn int_toSum (pair snd (const 0)).to₂
    (pair (const 0) (Primrec.succ.comp snd)).to₂).of_eq fun z => by
    cases z with
    | ofNat a => simp [posNeg, Equiv.intEquivNatSumNat]; rfl
    | negSucc a => simp [posNeg, Equiv.intEquivNatSumNat]

theorem int_fromPair : Primrec fromPair :=
  (int_ofSum.comp (Primrec.ite (nat_le.comp snd fst) (sumInl.comp (nat_sub.comp fst snd))
    (sumInr.comp (nat_sub.comp (nat_sub.comp snd fst) (const 1))))).of_eq fun p => by
    rcases p with ⟨a, b⟩
    simp only [fromPair]
    split_ifs with h
    · simp [Equiv.intEquivNatSumNat]; omega
    · simp [Equiv.intEquivNatSumNat, Int.negSucc_eq]; omega

/-- Shorthand: the positive and negative parts of the two arguments. -/
private theorem pp₁ : Primrec fun p : ℤ × ℤ => (posNeg p.1).1 := fst.comp (int_posNeg.comp fst)
private theorem pn₁ : Primrec fun p : ℤ × ℤ => (posNeg p.1).2 := snd.comp (int_posNeg.comp fst)
private theorem pp₂ : Primrec fun p : ℤ × ℤ => (posNeg p.2).1 := fst.comp (int_posNeg.comp snd)
private theorem pn₂ : Primrec fun p : ℤ × ℤ => (posNeg p.2).2 := snd.comp (int_posNeg.comp snd)

theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) :=
  (int_fromPair.comp (pair (nat_add.comp pp₁ pp₂) (nat_add.comp pn₁ pn₂))).of_eq fun p => by
    have h1 := posNeg_spec p.1; have h2 := posNeg_spec p.2
    simp only [fromPair]; push_cast; omega

theorem int_neg : Primrec (fun z : ℤ => -z) :=
  (int_fromPair.comp (pair (snd.comp int_posNeg) (fst.comp int_posNeg))).of_eq fun z => by
    have h := posNeg_spec z
    simp only [fromPair]; omega

theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (int_add.comp fst (int_neg.comp snd)).of_eq fun p => by simp [sub_eq_add_neg]

theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) :=
  (int_fromPair.comp (pair
    (nat_add.comp (nat_mul.comp pp₁ pp₂) (nat_mul.comp pn₁ pn₂))
    (nat_add.comp (nat_mul.comp pp₁ pn₂) (nat_mul.comp pn₁ pp₂)))).of_eq fun p => by
    have h1 := posNeg_spec p.1; have h2 := posNeg_spec p.2
    simp only [fromPair]
    conv_rhs => rw [← h1, ← h2]
    push_cast; ring

theorem int_le : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) :=
  (nat_le.comp (nat_add.comp pp₁ pn₂) (nat_add.comp pp₂ pn₁)).of_eq fun p => by
    have h1 := posNeg_spec p.1; have h2 := posNeg_spec p.2
    constructor <;> intro h <;> omega

end Ant.Comp
