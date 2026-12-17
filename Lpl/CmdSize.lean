import Lpl.CmdAnt
import Lpl.JoinSize

/-!
# The layout of a register program has polynomial size

For any register program `cs` whose fields are at most `w` bits wide, with registers below `2^w`:
**`cmdProgram_size`**: every level of its layout `cmdProgram (2^w) cs` has at most `4 · 8^w + 2`
nodes, and it has at most `(3w + 3)((w + 1) · |cs| + 1)` levels. Standard axioms only.
-/

namespace Ant

namespace RegProg

theorem toProgram_width (V : ℕ) (cs : List Cmd) {l : ℕ} (hl : l < (toProgram V cs).levels.length) :
    ((toProgram V cs).levels.getD l []).length = 2 * V ^ 3 + 1 := by
  rw [toProgram, Auto.toProgram_width _ hl]
  simp [toAuto, dead]; ring

/-- **The layout of a register program has polynomial size.** -/
theorem cmdProgram_size {w : ℕ} {cs : List Cmd} (hk : ∀ c ∈ cs, c.k ≤ w) :
    (∀ n, (cmdProgram (2 ^ w) cs).width n ≤ 4 * 8 ^ w + 2) ∧
      (cmdProgram (2 ^ w) cs).levels.length ≤ (3 * w + 3) * ((w + 1) * cs.length + 1) := by
  have hW : ∀ l ≤ (toProgram (2 ^ w) cs).levels.length,
      (toProgram (2 ^ w) cs).width l ≤ 2 * 8 ^ w + 1 := by
    intro l hl
    rw [Program.width_eq]
    split_ifs with h
    · rw [toProgram_width _ _ h, ← pow_mul, show 2 ^ (w * 3) = 8 ^ w by
        rw [mul_comm, pow_mul]; norm_num]
    · change 2 ≤ 2 * 8 ^ w + 1
      have := Nat.one_le_two_pow (n := 3 * w)
      rw [pow_mul] at this
      norm_num at this
      omega
  refine ⟨fun n => ?_, ?_⟩
  · have := Program.joinTree_width _ _ hW n
    simp only [cmdProgram]
    omega
  · have h8 : 2 * (2 * 8 ^ w + 1) ≤ 2 ^ (3 * w + 2) + 3 := by
      rw [pow_add, pow_mul]; norm_num; omega
    have := Program.joinTree_levels_le _ _ _ (fun l hl => hW l hl.le) h8
    have hL : (toProgram (2 ^ w) cs).levels.length ≤ (w + 1) * cs.length + 1 := by
      rw [toProgram_levels]
      have := sum_le hk
      omega
    simp only [cmdProgram]
    calc _ ≤ (toProgram (2 ^ w) cs).levels.length * (3 * w + 2 + 1) := this
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul (by omega) hL

end RegProg

end Ant
