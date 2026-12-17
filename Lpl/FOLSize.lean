import Lpl.FOLAnt
import Lpl.CmdSize

/-!
# The layout that checks first-order derivations has polynomial size

**`FDims.antSize`**: for fields of `w ≥ 3` bits, every level of the layout for `φ` has at most
`4 · 8^w + 2` nodes, and it has at most `(3w + 3)((w + 1)(6M + 134C + 129N + size φ · (depth φ + 4))
+ 1)` levels (for `N > 0`): 6 commands per table node, 134 per claim, 129 per line, and for the
target at most `size φ · (depth φ + 4)`, where an atom counts its argument list. So for `M, C, N ≤
2^w` it has polynomially many nodes in `2^w` and the size of `φ`. Standard axioms only.
-/

namespace Ant

namespace FOL

/-- A formula's size, counting the cells of argument lists. -/
def Formula.size : Formula → ℕ
  | .atom _ xs => xs.length + 2
  | .neg φ => φ.size + 1
  | .imp φ ψ => φ.size + ψ.size + 1
  | .all φ => φ.size + 1

/-- A formula's depth, counting the cells of argument lists. -/
def Formula.depth : Formula → ℕ
  | .atom _ xs => xs.length + 1
  | .neg φ => φ.depth + 1
  | .imp φ ψ => max φ.depth ψ.depth + 1
  | .all φ => φ.depth + 1

namespace FDims

variable (d : FDims)

theorem argsCmds_length : ∀ (xs : List ℕ) (path : List Bool),
    (d.argsCmds path xs).length ≤ (xs.length + 1) * (path.length + xs.length + 4) := by
  intro xs
  induction xs with
  | nil => intro path; simp [argsCmds, chaseCmds]
  | cons v vs ih =>
    intro path
    have := ih (path ++ [true])
    simp only [List.length_append, List.length_singleton] at this
    simp only [argsCmds, chaseCmds, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_nil]
    nlinarith

/-- The target's commands. -/
theorem formCmds_length : ∀ (ψ : Formula) (path : List Bool),
    (d.formCmds path ψ).length ≤ ψ.size * (path.length + ψ.depth + 4) := by
  intro ψ
  induction ψ with
  | atom r xs =>
    intro path
    have := d.argsCmds_length xs (path ++ [true])
    simp only [List.length_append, List.length_singleton] at this
    simp only [formCmds, chaseCmds, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_nil, Formula.size, Formula.depth]
    nlinarith
  | neg φ ih | all φ ih =>
    intro path
    have := ih (path ++ [false])
    simp only [List.length_append, List.length_singleton] at this
    simp only [formCmds, chaseCmds, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_nil, Formula.size, Formula.depth]
    nlinarith
  | imp φ ψ ihφ ihψ =>
    intro path
    have h1 := ihφ (path ++ [false])
    have h2 := ihψ (path ++ [true])
    simp only [List.length_append, List.length_singleton] at h1 h2
    simp only [formCmds, chaseCmds, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_nil, Formula.size, Formula.depth]
    have e1 : φ.size * (path.length + 1 + φ.depth + 4) ≤
        φ.size * (path.length + max φ.depth ψ.depth + 1 + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : ψ.size * (path.length + 1 + ψ.depth + 4) ≤
        ψ.size * (path.length + max φ.depth ψ.depth + 1 + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    have hK : (φ.size + ψ.size + 1) * (path.length + (max φ.depth ψ.depth + 1) + 4) =
        φ.size * (path.length + max φ.depth ψ.depth + 1 + 4) +
          ψ.size * (path.length + max φ.depth ψ.depth + 1 + 4) +
            (path.length + max φ.depth ψ.depth + 1 + 4) := by ring
    omega

/-- **The number of commands.** -/
theorem encCmds_length (φ : Formula) (hN : 0 < d.N) :
    (d.encCmds φ).length ≤ 6 * d.M + 134 * d.C + 129 * d.N + φ.size * (φ.depth + 4) := by
  simp only [encCmds, Nat.pos_iff_ne_zero.1 hN, ↓reduceIte, List.length_append,
    List.length_flatMap]
  have ht : ∀ n, (d.tableCmds n).length = 6 := fun n => rfl
  have hc : ∀ c, (d.claimCmds c).length = 134 := fun c => by
    simp [claimCmds, claimHead, atomC, negC, impC, allC, consC, passC, passY, kindG, subC]
  have hl : ∀ ℓ, (d.lineCmds ℓ).length = 129 := fun ℓ => by
    simp [lineCmds, headCmds, kCmds, sCmds, cpCmds, allECmds, allDCmds, mpCmds, genCmds, badCmds]
  simp only [ht, hc, hl, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  have := d.formCmds_length φ []
  simp only [List.length_nil, Nat.zero_add] at this
  omega

/-- Every field the program reads is at most `w` bits wide. -/
theorem encCmds_k (hw3 : 3 ≤ d.w) (φ : Formula) : ∀ c ∈ d.encCmds φ, c.k ≤ d.w := by
  intro c hc
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (d.encCmds_ok hw3 φ c hc).1

/-- **The layout that checks first-order derivations of `φ` has polynomial size.** -/
theorem antSize (hw3 : 3 ≤ d.w) (φ : Formula) (hN : 0 < d.N) :
    (∀ n, (RegProg.cmdProgram (2 ^ d.w) (d.encCmds φ)).width n ≤ 4 * 8 ^ d.w + 2) ∧
      (RegProg.cmdProgram (2 ^ d.w) (d.encCmds φ)).levels.length ≤
        (3 * d.w + 3) *
          ((d.w + 1) * (6 * d.M + 134 * d.C + 129 * d.N + φ.size * (φ.depth + 4)) + 1) := by
  obtain ⟨h1, h2⟩ := RegProg.cmdProgram_size (d.encCmds_k hw3 φ)
  refine ⟨h1, h2.trans ?_⟩
  have := d.encCmds_length φ hN
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ this) _)

end FDims

end FOL

end Ant
