import Lpl.EncProg
import Lpl.DagCert

/-!
# The branching program for derivations has polynomial size

**`encProgram_width`**: every level of `encProgram φ` has `2 · 2^(3w) + 1` nodes.
**`encProgram_levels`**: it has at most `(w + 1) · (4M + 76N + size φ · (depth φ + 4)) + 1` levels
(for `N > 0`): a level per bit read and one per command, every field at most `w` bits wide, 4
commands per table node, 76 per line, and for the target at most `size φ · (depth φ + 4)`.

So for fields of `w` bits, `M ≤ 2^w` nodes and `N ≤ 2^w` lines, the program has polynomially many
nodes in `2^w`, `N` and the size of `φ`.
-/

namespace Ant

/-- A formula's depth. -/
def Form.depth : Form → ℕ
  | .var _ => 0
  | .neg f => f.depth + 1
  | .and f g => max f.depth g.depth + 1
  | .or f g => max f.depth g.depth + 1
  | .imp f g => max f.depth g.depth + 1

namespace Auto

theorem toProgram_width (A : Auto) {l : ℕ} (hl : l < A.toProgram.levels.length) :
    (A.toProgram.levels.getD l []).length = A.W := by
  simp only [toProgram] at hl ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  rcases Nat.lt_or_ge l A.steps.length with h | h
  · rw [List.getElem_append_left (by simpa using h)]; simp
  · have hl' : l = A.steps.length := by simp at hl; omega
    subst hl'
    simp

end Auto

namespace RegProg

theorem compileCmd_length (V : ℕ) (c : Cmd) : (compileCmd V c).length = c.k + 1 := by
  simp [compileCmd]

theorem steps_length (V : ℕ) (cs : List Cmd) :
    (cs.flatMap (compileCmd V)).length = (cs.map fun c => c.k + 1).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [List.flatMap_cons, compileCmd_length, ih]

theorem sum_le {cs : List Cmd} {w : ℕ} (h : ∀ c ∈ cs, c.k ≤ w) :
    (cs.map fun c => c.k + 1).sum ≤ (w + 1) * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h c List.mem_cons_self
    have := ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    nlinarith

/-- The levels of a compiled program: a level per bit read and per command, and one more. -/
theorem toProgram_levels (V : ℕ) (cs : List Cmd) :
    (toProgram V cs).levels.length = (cs.map fun c => c.k + 1).sum + 1 := by
  rw [toProgram, Auto.toProgram_levels]
  simp only [toAuto]
  rw [steps_length]

end RegProg

namespace Dims

variable (d : Dims)

/-- The target's commands. -/
theorem formCmds_length : ∀ (ψ : Form) (path : List Bool),
    (d.formCmds path ψ).length ≤ ψ.size * (path.length + ψ.depth + 4) := by
  intro ψ
  induction ψ with
  | var k => intro path; simp [formCmds, chaseCmds, Form.size, Form.depth]
  | neg f ih =>
    intro path
    have := ih (path ++ [false])
    simp only [List.length_append, List.length_singleton] at this
    simp only [formCmds, chaseCmds, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_nil, Form.size, Form.depth]
    nlinarith
  | and f g ihf ihg | or f g ihf ihg | imp f g ihf ihg =>
    intro path
    have h1 := ihf (path ++ [false])
    have h2 := ihg (path ++ [true])
    simp only [List.length_append, List.length_singleton] at h1 h2
    simp only [formCmds, chaseCmds, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_nil, Form.size, Form.depth]
    have e1 : f.size * (path.length + 1 + f.depth + 4) ≤
        f.size * (path.length + max f.depth g.depth + 1 + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : g.size * (path.length + 1 + g.depth + 4) ≤
        g.size * (path.length + max f.depth g.depth + 1 + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    have hK : (f.size + g.size + 1) * (path.length + (max f.depth g.depth + 1) + 4) =
        f.size * (path.length + max f.depth g.depth + 1 + 4) +
          g.size * (path.length + max f.depth g.depth + 1 + 4) +
            (path.length + max f.depth g.depth + 1 + 4) := by ring
    omega

/-- **The number of commands.** -/
theorem encCmds_length (φ : Form) (hN : 0 < d.N) :
    (d.encCmds φ).length ≤ 4 * d.M + 76 * d.N + φ.size * (φ.depth + 4) := by
  simp only [encCmds, Nat.pos_iff_ne_zero.1 hN, ↓reduceIte, List.length_append,
    List.length_flatMap]
  have ht : ∀ n, (d.tableCmds n).length = 4 := fun n => rfl
  have hl : ∀ ℓ, (d.lineCmds ℓ).length = 76 := fun ℓ => by
    simp [lineCmds, headCmds, kCmds, sCmds, cpCmds, mpCmds]
  simp only [ht, hl, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  have := d.formCmds_length φ []
  simp only [List.length_nil, Nat.zero_add] at this
  omega

/-- Every field the program reads is at most `w` bits wide. -/
theorem encCmds_k (hw3 : 3 ≤ d.w) (φ : Form) : ∀ c ∈ d.encCmds φ, c.k ≤ d.w := by
  intro c hc
  have h := (d.encCmds_ok hw3 φ c hc).1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h

/-- **Every level has `2 · 2^(3w) + 1` nodes.** -/
theorem encProgram_width (φ : Form) {l : ℕ} (hl : l < (d.encProgram φ).levels.length) :
    ((d.encProgram φ).levels.getD l []).length = 2 * (2 ^ d.w) ^ 3 + 1 := by
  rw [encProgram, RegProg.toProgram, Auto.toProgram_width _ hl]
  simp [RegProg.toAuto, RegProg.dead]; ring

/-- **The number of levels is polynomial.** -/
theorem encProgram_levels (hw3 : 3 ≤ d.w) (φ : Form) (hN : 0 < d.N) :
    (d.encProgram φ).levels.length ≤
      (d.w + 1) * (4 * d.M + 76 * d.N + φ.size * (φ.depth + 4)) + 1 := by
  rw [encProgram, RegProg.toProgram_levels]
  have h1 := RegProg.sum_le (d.encCmds_k hw3 φ)
  have h2 := d.encCmds_length φ hN
  have h3 := Nat.mul_le_mul_left (d.w + 1) h2
  omega

end Dims

end Ant
