import Lpl.Certificate
import Lpl.Readout

/-!
# An example: lifting the identity of G' to a highway in G

The quotient map goes `π : G → G'`. Going back is a *lift*: pick an element of `G` over a
given element of `G'`. (There is no homomorphism back: `G'` is finite and the only finite
subgroups of `G` are rotations, never translations.)

The example:

1. start at the **identity** of G', the closed answer;
2. lift it to `g = ⟨0, (-2, 2)⟩ ∈ G`, translation by (−2, 2). Everything over the
   identity is a translation in the lattice spanned by (2, 2) and (2, −2);
3. realise `g` by an actual ant: the **seed**, a pattern of 21 black cells, whose walk is
   a highway with cycle `g` **from step 0**.

The seed was cut out of the classic ant at step 10497 = 9977 + 5·104: the certificate
says that from then on the ant only reads cells in the half-plane ahead of it, so
deleting everything behind (the chaotic debris) changes nothing.

A second seed, `seedShifted`, is cut at step 10414, which is 21 steps into a period. Its
cycle is the **conjugate** `r g r⁻¹` (r = quarter-turn): the same highway seen from a
different phase. That is why `N` had to be a *normal* subgroup: it must contain every
conjugate of `g`, so that every phase of the highway still reads as the identity.

Results:

* `seed_highway`: the seed is a highway with period 104 from step 0;
* `seed_cycle`: its cycle is exactly `g`;
* `seed_walk`: after `k` periods its walk is `g ^ k`, a translation by `k • (−2, 2)`.
  Never the identity in `G` for `k ≥ 1`; the ant runs off forever;
* `seed_readout`: but its readout `π (walk)` is the identity of G' at **every** period;
* `seedShifted_cycle`, `seedShifted_readout`: the phase-shifted seed has the conjugate
  cycle, which also maps to the identity of G'.

These are checked by Lean's kernel directly (`decide +kernel`), with no `native_decide`.
-/

namespace Ant

/-- The seed: 21 black cells, ant at the origin facing west (heading 3). -/
def seed : State :=
  ⟨(0, 0), 3, {(-2, -4), (-2, -3), (-2, 0), (-2, 1), (-1, -5), (-1, -2), (-1, -1), (-1, 0),
    (-1, 1), (0, -6), (0, -5), (0, -4), (0, 0), (1, -6), (1, -5), (1, -4), (1, -3),
    (1, -2), (2, -5), (3, -4), (3, -3)}⟩

/-- The certificate holds for the seed at step 0, with period 104 and margin 0. -/
theorem seed_cert : Cert seed 0 104 0 := by decide +kernel

/-- **The seed is a highway from step 0**: its bits repeat with period 104 forever. -/
theorem seed_highway : IsHighway seed 0 104 := cert_sound seed_cert

/-- **The seed's cycle is exactly `g`**: the lift of the identity of G' we chose. -/
theorem seed_cycle : cycle seed 0 104 = g := by decide +kernel

/-- A pure translation, raised to the power `k`, translates `k` times as far. -/
theorem translation_pow (t : Pos) (k : ℕ) : (⟨0, t⟩ : Motion) ^ k = ⟨0, k • t⟩ := by
  induction k with
  | zero => rw [pow_zero, one_def, zero_nsmul]
  | succ k ih => rw [pow_succ, ih, mul_def]; simp [succ_nsmul]

/-- **In G, the seed's walk after `k` periods is `g ^ k`**: translation by `k • (−2, 2)`. -/
theorem seed_walk (k : ℕ) : walk seed (k * 104) = ⟨0, k • ((-2, 2) : Pos)⟩ := by
  have h := walk_highway seed_highway k
  rw [zero_add, seed_cycle] at h
  rw [h, show walk seed 0 = 1 from rfl, one_mul, g, translation_pow]

/-- **In G the walk never returns**: after `k ≥ 1` periods it is not the identity. -/
theorem seed_walk_ne_one {k : ℕ} (hk : 1 ≤ k) : walk seed (k * 104) ≠ 1 := by
  rw [seed_walk, one_def]
  intro h
  have := congrArg (fun m : Motion => m.trans.1) h
  simp at this
  omega

/-- **In G' the readout is the identity at every period**: 1 · 1 · 1 ⋯ = 1. -/
theorem seed_readout (k : ℕ) : π (walk seed (k * 104)) = 1 := by
  have h := readout_closes seed_highway (by rw [seed_cycle]; exact π_g) k
  rw [zero_add] at h
  rw [h, show walk seed 0 = 1 from rfl, map_one]

/-! ## The same highway at a different phase: a conjugate -/

/-- Cut 21 steps into a period (at step 10414): ant at the origin facing south. -/
def seedShifted : State :=
  ⟨(0, 0), 2, {(-3, 0), (-3, 1), (-2, -3), (-2, -2), (-2, 1), (-2, 2), (-1, -4), (-1, -2),
    (-1, -1), (-1, 1), (0, -5), (0, -4), (0, -3), (0, -2), (1, -5), (1, -4), (1, -3),
    (1, -2), (1, -1), (2, -4), (3, -3)}⟩

theorem seedShifted_highway : IsHighway seedShifted 0 104 := cert_sound (m := 0) (by decide +kernel)

/-- Its cycle is the conjugate `r g r⁻¹` of `g` by the quarter-turn `r = ⟨1, 0⟩`:
translation by (2, 2) instead of (−2, 2). -/
theorem seedShifted_cycle :
    cycle seedShifted 0 104 = ⟨1, 0⟩ * g * (⟨1, 0⟩ : Motion)⁻¹ := by decide +kernel

/-- Conjugates of `g` also map to the identity of G', because `N` is normal. -/
theorem seedShifted_readout (k : ℕ) : π (walk seedShifted (k * 104)) = 1 := by
  have hc : π (cycle seedShifted 0 104) = 1 := by
    rw [seedShifted_cycle, map_mul, map_mul, π_g, mul_one, map_inv, mul_inv_cancel]
  have h := readout_closes seedShifted_highway hc k
  rw [zero_add] at h
  rw [h, show walk seedShifted 0 = 1 from rfl, map_one]

end Ant
