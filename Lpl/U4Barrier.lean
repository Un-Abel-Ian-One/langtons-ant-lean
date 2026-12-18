import Lpl.Ulrich
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A finite-readout barrier for u4, in the pattern of the ant's barrier

The ant's barrier (`no_finite_abelian_readout`, `Lpl/Barrier2.lean`): no readout of the starting
grid through a finite abelian group decides which way the highway runs. The proof is pigeonhole:
the ant computes an OR of more bits than the group has elements, so two inputs with different
answers get the same readout.

The same holds for derivability from Ulrich's u4 (`Lpl/Ulrich.lean`). A **readout** of formulas
is a map `ψ` into a finite set that is compositional for `→`: `ψ (X → Y)` depends only on `ψ X`
and `ψ Y`. Every finite matrix under a fixed valuation is one. **`no_finite_readout`**: no such
readout, with any property `P` of its values, satisfies "`F` follows from u4 exactly when
`P (ψ F)`". So derivability from u4 cannot be read off any finite summary of the formula, even
though the ant checks a given derivation (`Lpl/SingleAxiomAnt.lean`).

The proof follows u4's chain of theorems. With every spare variable equal to one variable `s`,
the chain is `(A 0, B 0) = (a, C b a c)` and `(A (k+1), B (k+1)) = (B k → s, A k → s)`, and
`C (A k) (B k) s` follows from u4 for every `k` (`chain_derivable`, each step one modus ponens
with an instance of u4). Pigeonhole gives `m ≠ n` with the same readout of `A m, B m` and
`A n, B n`; then the mixed formula `C (A m) (B n) s` has the readout of a theorem, but it does not
follow from u4 (`mixed_not_derivable`): by u4's invariant it would need `R (A m) (B n)`, and
`R` relates `A i` to `B j` only when `i = j` (`R_chain`).

Standard axioms only.
-/

namespace Ant
namespace Ulrich

local infixr:25 " ⇒ " => Form.imp

/-- The spare variable. -/
def sv : Form := .var 3

/-- u4's chain, every spare variable set to `s` (variable 3); `a, b, c` are variables 0, 1, 2. -/
def ch : ℕ → Form × Form
  | 0 => (.var 0, C (.var 1) (.var 0) (.var 2))
  | k + 1 => ((ch k).2 ⇒ sv, (ch k).1 ⇒ sv)

/-- **Every formula of the chain follows from u4.** -/
theorem chain_derivable : ∀ k, Derivable u4 (C (ch k).1 (ch k).2 sv) := by
  intro k
  induction k with
  | zero =>
    -- minor: the u4 instance ((d → b) → a) → C b a c;
    -- major: the u4 instance whose conclusion is C a (C b a c) s
    have h0 : Derivable u4 (U (.var 4) (.var 1) (.var 0) (.var 2)) := by
      have := Derivable.inst (ax := u4) (fun n => if n = 0 then .var 4 else
        if n = 1 then .var 1 else if n = 2 then .var 0 else if n = 3 then .var 2 else .var n)
      simpa [u4_subst] using this
    have hmaj : Derivable u4 (U (.var 4 ⇒ .var 1) (.var 0) (C (.var 1) (.var 0) (.var 2)) sv) := by
      have := Derivable.inst (ax := u4) (fun n => if n = 0 then .var 4 ⇒ .var 1 else
        if n = 1 then .var 0 else if n = 2 then C (.var 1) (.var 0) (.var 2) else
        if n = 3 then sv else .var n)
      simpa [u4_subst] using this
    exact Derivable.mp h0 hmaj
  | succ k ih =>
    -- major: u4 instance with x = A k, y = B k → s, z = A k → s
    have hmaj : Derivable u4 (U (ch k).1 ((ch k).2 ⇒ sv) ((ch k).1 ⇒ sv) sv) := by
      have := Derivable.inst (ax := u4) (fun n => if n = 0 then (ch k).1 else
        if n = 1 then (ch k).2 ⇒ sv else if n = 2 then (ch k).1 ⇒ sv else
        if n = 3 then sv else .var n)
      simpa [u4_subst] using this
    exact Derivable.mp ih hmaj

/-- **`R` relates the chain's `A i` to its `B j` only when `i = j`.** -/
theorem R_chain {u v : Form} (h : R u v) : ∀ i j, (ch i).1 = u → (ch j).2 = v → i = j := by
  induction h with
  | base a p c =>
    intro i j hi hj
    cases j with
    | zero =>
      simp only [ch, C, Form.imp.injEq] at hj
      obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hj
      cases i with
      | zero => rfl
      | succ i => simp [ch] at hi
    | succ j => simp [ch, C, sv] at hj
  | step r _ ih =>
    intro i j hi hj
    cases i with
    | zero => simp [ch] at hi
    | succ i =>
      simp only [ch, Form.imp.injEq] at hi
      obtain ⟨hb, hr⟩ := hi
      cases j with
      | zero =>
        simp only [ch, C, Form.imp.injEq] at hj
        obtain ⟨-, hj⟩ := hj
        rw [← hr] at hj
        simp [sv] at hj
      | succ j =>
        simp only [ch, Form.imp.injEq] at hj
        obtain ⟨ha, -⟩ := hj
        have := ih j i ha hb
        omega

/-- `C u v s` is never an instance of u4 (it would make the variable `s` an implication). -/
theorem C_not_u4 (u v x y z w : Form) : C u v sv ≠ U x y z w := by
  intro h
  simp [C, U, sv] at h

/-- **The mixed formulas do not follow from u4.** -/
theorem mixed_not_derivable {m n : ℕ} (hmn : m ≠ n) :
    ¬ Derivable u4 (C (ch m).1 (ch n).2 sv) := by
  intro hd
  rcases hd.good with ⟨x, y, z, w, e⟩ | ⟨a, b, r, hR, e⟩
  · exact C_not_u4 _ _ _ _ _ _ e
  · simp only [C, Form.imp.injEq] at e
    obtain ⟨⟨rfl, rfl, -⟩, -⟩ := e
    exact hmn (R_chain hR m n rfl rfl)

/-- **No finite readout decides derivability from u4.** For any finite type `V`, any readout
`ψ` of formulas in `V` for which `ψ (X → Y)` is a function of `ψ X` and `ψ Y`, and any property
`P` of `V`, it is false that a formula follows from u4 exactly when `P (ψ F)`. -/
theorem no_finite_readout {V : Type*} [Finite V] (ψ : Form → V) (f : V → V → V)
    (hψ : ∀ X Y, ψ (X ⇒ Y) = f (ψ X) (ψ Y)) (P : V → Prop) :
    ¬ ∀ F, Derivable u4 F ↔ P (ψ F) := by
  intro h
  obtain ⟨m, n, hmn, hval⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (ψ (ch k).1, ψ (ch k).2))
  simp only [Prod.mk.injEq] at hval
  have hsame : ψ (C (ch m).1 (ch n).2 sv) = ψ (C (ch n).1 (ch n).2 sv) := by
    simp only [C, hψ, hval.1]
  have hP := (h _).1 (chain_derivable n)
  rw [← hsame] at hP
  exact mixed_not_derivable hmn ((h _).2 hP)

end Ulrich
end Ant
