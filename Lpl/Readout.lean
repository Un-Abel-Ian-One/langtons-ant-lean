import Lpl.Highway
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The readout group G' = G / ⟨⟨g⟩⟩

`g` is the group element of one period of the classic highway (104 bits). G' is the
quotient of G by the smallest normal subgroup containing `g`, and `π : G → G'` is the
quotient map.

* `π_g`: `g` maps to the identity of G'.
* `readout_universal`: every homomorphism that sends `g` to the identity factors
  through G' in exactly one way. G' is the *most informative* readout that still
  sends the highway to the identity.
* `readout_closes`: once the ant is on a highway whose cycle maps to the identity,
  the readout of the walk stops changing: every period maps to 1·1·1⋯ = 1.
-/

namespace Ant

/-- The group element of one period of the classic highway. It is computed in
`Explore.lean` as `cycle start 9977 104` by running the ant (computed, not yet proved). -/
def g : Motion := ⟨0, (-2, 2)⟩

/-- ⟨⟨g⟩⟩: the smallest normal subgroup of G containing `g`. -/
def N : Subgroup Motion := Subgroup.normalClosure {g}

instance : N.Normal := Subgroup.normalClosure_normal

/-- The readout group G' = G / ⟨⟨g⟩⟩. -/
abbrev G' := Motion ⧸ N

/-- The readout map π : G → G'. -/
def π : Motion →* G' := QuotientGroup.mk' N

/-- `g` maps to the identity of G'. -/
theorem π_g : π g = 1 :=
  (QuotientGroup.eq_one_iff g).2 (Subgroup.subset_normalClosure rfl)

/-- So every power of `g` maps to the identity: 1·1·1⋯1 = 1. -/
theorem π_g_pow (k : ℕ) : π (g ^ k) = 1 := by
  rw [map_pow, π_g, one_pow]

/-- **Universal property.** Any homomorphism `f : G → H` with `f g = 1` factors
through G' in exactly one way: `f = f' ∘ π`. -/
theorem readout_universal {H : Type*} [Group H] (f : Motion →* H) (hf : f g = 1) :
    ∃! f' : G' →* H, f'.comp π = f := by
  have hN : N ≤ f.ker :=
    Subgroup.normalClosure_le_normal (by simpa [Set.singleton_subset_iff] using hf)
  refine ⟨QuotientGroup.lift N f hN, ?_, ?_⟩
  · ext x; rfl
  · intro f' hf'
    apply QuotientGroup.monoidHom_ext
    ext x
    exact DFunLike.congr_fun hf' x

/-! ## The walk's readout closes on a highway -/

/-- Reading `m + n` bits = reading `m`, then `n` more from where the ant got to. -/
theorem bits_add (s : State) (m n : ℕ) : bits s (m + n) = bits s m ++ bits (run m s) n := by
  induction m generalizing s with
  | zero => simp [bits, run]
  | succ m ih =>
    rw [Nat.succ_add, bits, bits, ih]
    simp [run, Function.iterate_succ_apply]

/-- The walk so far, as one element of G: the product of its first `n` steps. -/
def walk (s : State) (n : ℕ) : Motion := wordMotion (bits s n)

/-- On a highway the walk grows by exactly one copy of the cycle element per period. -/
theorem walk_highway {s : State} {T p : ℕ} (h : IsHighway s T p) (k : ℕ) :
    walk s (T + k * p) = walk s T * cycle s T p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hword : bits (run (T + k * p) s) p = cycleWord s T p := by
      rw [cycleWord, bits_run, bits_run]
      exact List.map_congr_left (fun i _ => readBit_periodic h k i)
    have : T + (k + 1) * p = (T + k * p) + p := by ring
    rw [this, walk, bits_add, wordMotion_append, hword, ← walk, ih, ← cycle,
      pow_succ, mul_assoc]

/-- **The readout closes.** On a highway whose cycle element maps to the identity of G',
the readout of the walk is the same after every period: it has landed on a fixed
element and stays there forever. -/
theorem readout_closes {s : State} {T p : ℕ} (h : IsHighway s T p)
    (hc : π (cycle s T p) = 1) (k : ℕ) :
    π (walk s (T + k * p)) = π (walk s T) := by
  rw [walk_highway h, map_mul, map_pow, hc, one_pow, mul_one]

/-- The identity really occurs: the first four steps from a blank grid (four right
turns around a 2×2 square) are the identity of G. `decide` checks it by running the ant. -/
theorem walk_start_four : walk start 4 = 1 := by decide

end Ant
