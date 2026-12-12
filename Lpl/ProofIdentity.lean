import Lpl.CompactChecker
import Lpl.Reversible

/-!
# A lossless identity for proofs

For the compact resolution checker (`Lpl/CompactChecker.lean`):

* `proofGrid bits`: the starting grid for the 21-bit proof `bits` (the seed plus the switch
  cells of its true bits).
* `own_cells`: every one of the 21 bits owns a switch cell that no other bit shares and that is
  not in the seed. Checked by Lean's kernel on the compiled layout.
* `proofGrid_injective`: so **different proofs give different starting grids**.
* **`proof_identity_injective`**: combined with reversibility (`settled_injective`), for any
  rule choosing when to stop (for example, when the highway starts), different proofs always
  end in different grids. The grid a proof settles into is a lossless identity for the proof.

This file adds no `native_decide`: the checks are by `decide +kernel`.
-/

namespace Ant

/-- The starting grid for a 21-bit proof. -/
def proofGrid (bits : Fin 21 → Bool) : State :=
  seed.addBlack (compactLayout.black (encodeInput 21 bits))

/-- **Each bit owns a cell**: for every bit `v` there is a switch cell for `v` (true literal),
outside the seed, such that every switch cell at that position is also for `v`, with a true
literal. -/
theorem own_cells : ∀ v : Fin 21, ∃ c ∈ compactLayout.cells true 0 0,
    c.2.1 = v.val ∧ c.2.2 = true ∧ c.1 ∉ seed.black ∧
      ∀ c' ∈ compactLayout.cells true 0 0, c'.1 = c.1 → c'.2.1 = v.val ∧ c'.2.2 = true := by
  decide +kernel

/-- **Different proofs give different starting grids.** -/
theorem proofGrid_injective : Function.Injective proofGrid := by
  intro b b' h
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, b v ≠ b' v := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨c, hc, hvar, hpol, hseed, hown⟩ := own_cells v
  -- the owned cell is black in exactly one of the two grids
  have key : ∀ x : Fin 21 → Bool, c.1 ∈ (proofGrid x).black ↔ x v = true := by
    intro x
    simp only [proofGrid, State.addBlack, Finset.mem_union, DTree.black, List.mem_toFinset,
      List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro (h | ⟨c', ⟨hc', hx⟩, hpos⟩)
      · exact absurd h hseed
      · obtain ⟨this, hp⟩ := hown c' hc' hpos
        rw [this, hp] at hx
        simpa [encodeInput] using hx
    · intro hx
      exact Or.inr ⟨c, ⟨hc, by rw [hvar, hpol]; simpa [encodeInput] using hx⟩, rfl⟩
  have h1 := key b
  have h2 := key b'
  rw [h] at h1
  cases hb : b v <;> cases hb' : b' v <;> simp_all

/-- **A lossless identity for proofs.** For any rule `T` choosing when to stop, the pair
(stopping time, grid then) determines the proof. -/
theorem proof_identity_injective (T : State → ℕ) :
    Function.Injective fun bits =>
      (T (proofGrid bits), run (T (proofGrid bits)) (proofGrid bits)) :=
  (settled_injective T).comp proofGrid_injective

end Ant
