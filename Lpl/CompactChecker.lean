import Lpl.ResolutionChecker

/-!
# A compact resolution checker, small enough to run

`ant_checks_resolution` compiles the full truth table of the 21-bit checker: about two million
switch cells. Here the same checker is compiled from a **pruned** decision tree. It reads the
proof one bit at a time and stops, rejecting, as soon as no valid refutation starts with the
bits read so far. Only 4 of the 2²¹ inputs are valid refutations, so the tree has 77 branch
nodes and the layout is small enough to simulate (`tools/run_checker.py`).

* `BTree.trie k m S`: the decision tree testing variables `k, …, k+m-1` that accepts exactly
  the bit strings in `S`.
* `validProofs`: the 4 valid refutations, as found by a search.
* `resTree_correct`: on every input, the pruned tree agrees with `Res.checker`. This is a
  finite check over all 2²¹ inputs, evaluated by `native_decide` (see the trust section in the
  README).
* **`ant_checks_resolution_compact`** and **`ant_verdict_sound_compact`**: the same verdicts as
  `ant_checks_resolution`, for the compact layout `compactLayout`.
-/

set_option linter.style.native false

namespace Ant

/-- The decision tree that tests variables `k, …, k+m-1` in turn and accepts exactly the bit
strings (of length `m`, bit `i` for variable `k+i`) in `S`. A branch with no string left is a
rejecting leaf. -/
def BTree.trie : ℕ → ℕ → List (List Bool) → BTree
  | _, 0, S => .leaf (!S.isEmpty)
  | k, m + 1, S =>
    if S.isEmpty then .leaf false
    else
      .br k (BTree.trie (k + 1) m (S.filterMap fun l => match l with
                | false :: t => some t
                | _ => none))
        (BTree.trie (k + 1) m (S.filterMap fun l => match l with
                | true :: t => some t
                | _ => none))

/-- The number of branch nodes (switch cells before forced turns). -/
def BTree.size : BTree → ℕ
  | .leaf _ => 0
  | .br _ lo hi => 1 + lo.size + hi.size

namespace Res

/-- Bits as a string of `0`s and `1`s. -/
def ofString (s : String) : List Bool := s.toList.map (· == '1')

/-- The 4 valid 3-step refutations of `F`, little-endian as in `decode`. The second is
`refutation`. -/
def validProofs : List (List Bool) :=
  ["010110100010011010010", "000100101011010011010", "100110000001001010011",
    "000010010011000011011"].map ofString

/-- The pruned checker tree. -/
def resTree : BTree := BTree.trie 0 21 validProofs

/-- Check `p` on every assignment of variables `0, …, k-1`, with every other variable as in
`b`. -/
def forallBits (p : (ℕ → Bool) → Bool) : ℕ → (ℕ → Bool) → Bool
  | 0, b => p b
  | k + 1, b =>
    forallBits p k (Function.update b k false) && forallBits p k (Function.update b k true)

theorem forallBits_spec (p : (ℕ → Bool) → Bool) :
    ∀ (k : ℕ) (b x : ℕ → Bool), forallBits p k b = true → (∀ i, k ≤ i → x i = b i) →
      p x = true
  | 0, b, x, h, hx => by
    have : x = b := funext fun i => hx i (Nat.zero_le i)
    subst this; exact h
  | k + 1, b, x, h, hx => by
    simp only [forallBits, Bool.and_eq_true] at h
    have hxk : ∀ i, k ≤ i → x i = Function.update b k (x k) i := by
      intro i hi
      by_cases hik : i = k
      · subst hik; simp
      · rw [Function.update_of_ne hik]; exact hx i (by omega)
    cases hk : x k
    · exact forallBits_spec p k _ x h.1 (by simpa [hk] using hxk)
    · exact forallBits_spec p k _ x h.2 (by simpa [hk] using hxk)

/-- The pruned tree agrees with the checker on all 2²¹ inputs (a finite computation). -/
theorem resTree_check :
    forallBits (fun x => resTree.eval x == checker (fun i => x i)) 21 (fun _ => true) = true := by
  native_decide

theorem resTree_correct (bits : Fin 21 → Bool) :
    resTree.eval (encodeInput 21 bits) = checker bits := by
  have h := forallBits_spec _ 21 _ (encodeInput 21 bits) resTree_check
    (fun i hi => by simp [encodeInput, show ¬ i < 21 by omega])
  have hb : (fun i : Fin 21 => encodeInput 21 bits i) = bits := by
    funext i; simp [encodeInput]
  rw [hb] at h
  simpa using h

end Res

/-- The compact layout: the pruned tree, compiled with the constant bit as variable 21. -/
def compactLayout : DTree := (compileL Res.resTree false 21 true 0 0 1 1).1

/-- **The ant checks resolution refutations of `F`, on the compact layout.** For each 21-bit
input, the ant ends on a highway heading south-east exactly when the input is a valid
refutation. -/
theorem ant_checks_resolution_compact (bits : Fin 21 → Bool) :
    ∃ T, IsHighway (seed.addBlack (compactLayout.black (encodeInput 21 bits))) T 104 ∧
      ((run (T + 104) (seed.addBlack (compactLayout.black (encodeInput 21 bits)))).pos -
        (run T (seed.addBlack (compactLayout.black (encodeInput 21 bits)))).pos = shiftSE ↔
          Res.checker bits = true) := by
  have h := ant_computes Res.resTree 21 (encodeInput 21 bits) (by simp [encodeInput])
  rwa [Res.resTree_correct] at h

/-- **The verdict is sound**: if the ant runs south-east, `F` is unsatisfiable. -/
theorem ant_verdict_sound_compact (bits : Fin 21 → Bool) :
    ∃ T, IsHighway (seed.addBlack (compactLayout.black (encodeInput 21 bits))) T 104 ∧
      ((run (T + 104) (seed.addBlack (compactLayout.black (encodeInput 21 bits)))).pos -
        (run T (seed.addBlack (compactLayout.black (encodeInput 21 bits)))).pos = shiftSE →
          ¬ ∃ α : Fin 2 → Bool, ∀ C ∈ Res.F, C.Sat α) := by
  obtain ⟨T, hH, hiff⟩ := ant_checks_resolution_compact bits
  exact ⟨T, hH, fun h => Res.checker_sound bits (hiff.1 h)⟩

end Ant
