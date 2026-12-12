import Lpl.DeepTheorem
import Mathlib.Computability.RE

/-!
# The logical form of the highway conjecture: Π₂

The certificate check of `Lpl/DeepTheorem.lean` is primitive recursive (`prim_lcert`), and
certificates are complete (`cert_complete`). So:

* **"The ant settles" is Σ₁** (`hasHighway_iff_settles`): it says that some number `k` passes
  a primitive recursive test `settles l k` (`prim_settles`): `k` codes a certificate
  `(T, P, m)`. A true instance always has a finite witness that can be checked.
* **"The ant never settles" is Π₁** (`never_settles_iff`): every `k` fails the test.
* **Settling is semi-decidable** (`settles_re`): the set of configurations whose ant settles is
  recursively enumerable (Mathlib's `REPred`). Search the certificates in order.
* **The highway conjecture is Π₂** (`highwayConjecture_iff_settles`,
  `highwayConjecture_pi2`): it is equivalent to `∀ n, ∃ k, R n k = true` for a primitive
  recursive `R : ℕ → ℕ → Bool`, where `n` codes a finite configuration and `k` a certificate.

So the only statements about single configurations that can lack a finite witness are those
of the form "this ant never settles" (Π₁). A counterexample to the conjecture would be such a
configuration, and no simulation can confirm it.

Standard axioms only.
-/

namespace Ant

open Primrec Ant.Comp

/-- **The settling test**: number `k` codes a certificate `(T, P, m)` for the ant `l`. -/
def settles (l : LState) (k : ℕ) : Bool :=
  lcert l (candidate k).1 (candidate k).2.1 (candidate k).2.2

/-- The settling test is primitive recursive. -/
theorem prim_settles : Primrec₂ settles :=
  (prim_lcert.comp (pair fst (Primrec.ofNat (ℕ × ℕ × ℤ) |>.comp snd))).of_eq fun _ => rfl

/-- **"The ant settles" is Σ₁**: it holds exactly when some `k` passes the test. -/
theorem hasHighway_iff_settles (l : LState) : HasHighway l.toState ↔ ∃ k, settles l k = true := by
  unfold HasHighway
  rw [hasHighway_iff_cert]
  constructor
  · rintro ⟨T, P, m, h⟩
    exact ⟨Encodable.encode (T, P, m), by
      simp only [settles, candidate, Denumerable.ofNat_encode]; exact (lcert_iff _ _ _ _).2 h⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, _, _, (lcert_iff _ _ _ _).1 hk⟩

/-- **"The ant never settles" is Π₁**: every `k` fails the test. -/
theorem never_settles_iff (l : LState) :
    ¬ HasHighway l.toState ↔ ∀ k, settles l k = false := by
  rw [hasHighway_iff_settles]; simp

/-- Every state is the state of some list state. -/
theorem exists_lstate (s : State) : ∃ l : LState, l.toState = s :=
  ⟨⟨s.pos, s.heading, s.black.toList⟩, by simp [LState.toState]⟩

/-- **Settling is semi-decidable**: the configurations whose ant settles form a recursively
enumerable set. -/
theorem settles_re : REPred fun l : LState => HasHighway l.toState := by
  have hp : Partrec fun l : LState => Nat.rfind fun k => (settles l k : Part Bool) :=
    Partrec.rfind prim_settles.to_comp.partrec₂
  refine hp.dom_re.of_eq fun l => ?_
  rw [hasHighway_iff_settles]
  constructor
  · rintro ⟨n, hn, -⟩; exact ⟨n, by simpa using hn⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn, fun _ => by simp⟩

/-- **The highway conjecture, Π₂ over configurations**: for every finite configuration there is
a number passing the primitive recursive settling test. -/
theorem highwayConjecture_iff_settles :
    HighwayConjecture ↔ ∀ l : LState, ∃ k, settles l k = true := by
  constructor
  · intro h l; exact (hasHighway_iff_settles l).1 (h l.toState)
  · intro h s
    obtain ⟨l, rfl⟩ := exists_lstate s
    exact (hasHighway_iff_settles l).2 (h l)

/-- The test on codes: `n` codes a configuration (codes that decode to nothing pass). -/
def settlesCode (n k : ℕ) : Bool :=
  match Encodable.decode (α := LState) n with
  | none => true
  | some l => settles l k

theorem prim_settlesCode : Primrec₂ settlesCode :=
  (Primrec.option_casesOn (Primrec.decode.comp fst) (const true)
    (prim_settles.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))).of_eq fun p => by
      cases h : Encodable.decode (α := LState) p.1 <;> simp [settlesCode, h]

/-- **The highway conjecture is a Π₂ sentence of arithmetic**: it is equivalent to
`∀ n, ∃ k, R n k = true` for a primitive recursive `R : ℕ → ℕ → Bool`. -/
theorem highwayConjecture_pi2 :
    ∃ R : ℕ → ℕ → Bool, Primrec₂ R ∧ (HighwayConjecture ↔ ∀ n, ∃ k, R n k = true) := by
  refine ⟨settlesCode, prim_settlesCode, ?_⟩
  rw [highwayConjecture_iff_settles]
  constructor
  · intro h n
    cases hn : Encodable.decode (α := LState) n with
    | none => exact ⟨0, by simp [settlesCode, hn]⟩
    | some l =>
      obtain ⟨k, hk⟩ := h l
      exact ⟨k, by simp [settlesCode, hn, hk]⟩
  · intro h l
    obtain ⟨k, hk⟩ := h (Encodable.encode l)
    exact ⟨k, by simpa [settlesCode] using hk⟩

end Ant
