import Lpl.Certificate

/-!
# The classic highway is real

Starting from a blank grid, the ant settles onto its 104-step highway, and stays on
it **forever**.

The proof combines the certificate (`cert_sound`, an ordinary proof) with two finite
computations: the certificate check at step 10414, and the bits between steps 9977
and 10414. Those computations replay over 10,000 ant steps, which is too slow for
Lean's kernel, so they use `native_decide`, which trusts Lean's compiler to run the
check correctly. `#print axioms classic_highway` lists one extra axiom per such check
(named `..._native.native_decide.ax_...`). Every theorem in the other files avoids them.
-/

-- This file uses `native_decide` deliberately; see the note above.
set_option linter.style.native false

namespace Ant

/-- A computed list `w` repeats with period `p` for its first `L` positions. -/
def periodicFor (w : List Color) (L p : ℕ) : Bool :=
  (List.range L).all fun i => w[i + p]? == w[i]?

theorem periodicFor_spec {w : List Color} {L p : ℕ} (h : periodicFor w L p = true) :
    ∀ i < L, w[i + p]? = w[i]? := by
  intro i hi
  simp only [periodicFor, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h i hi

/-- A highway from step `T'` extends back to `T` if the bits between them already repeat. -/
theorem IsHighway.extend_back {s : State} {T T' p : ℕ} (h : IsHighway s T' p)
    (hfin : ∀ n, T ≤ n → n < T' → readBit s (n + p) = readBit s n) : IsHighway s T p := by
  refine ⟨h.1, fun n hn => ?_⟩
  by_cases hn' : n < T'
  · exact hfin n hn hn'
  · exact h.2 n (by omega)

/-- **From step 10414 on, the bits repeat with period 104 forever.** -/
theorem classic_highway_10414 : IsHighway start 10414 104 :=
  cert_sound (m := 44) (by native_decide)

/-- The bits between steps 9977 and 10414 already repeat (a finite computation). -/
theorem classic_bits_9977 : periodicFor (bits (run 9977 start) (437 + 104)) 437 104 = true := by
  native_decide

/-- **The classic highway: from step 9977 on, the ant's bits repeat with period 104
forever.** -/
theorem classic_highway : IsHighway start 9977 104 := by
  refine classic_highway_10414.extend_back fun n hn hn' => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := periodicFor_spec classic_bits_9977 i (by omega)
  rw [bits_run, List.getElem?_map, List.getElem?_map,
    List.getElem?_range (show i + 104 < 437 + 104 by omega),
    List.getElem?_range (show i < 437 + 104 by omega), Option.map_some, Option.map_some] at h
  rw [Nat.add_assoc]
  exact Option.some.inj h

end Ant
