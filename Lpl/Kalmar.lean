import Lpl.HilbertLemmas
import Mathlib.Data.Finset.Insert

/-!
# Kalmár's lemma, and completeness for `→` and `¬`

The Hilbert system (K, S, CP and modus ponens) speaks about `→` and `¬`. `Form.ImpNeg f` says
`f` uses only variables, `¬` and `→`.

* `f.signed x`: `f` if `f` is true under the assignment `x`, and `¬f` if it is false. The
  **literal** `lit x n` is the variable `n` signed this way: `n` or `¬n`.
* **`kalmar`** (Kalmár's lemma): from any assumptions that include the literals of `f`'s
  variables, `f.signed x` can be derived. The truth table of `f`, row by row, becomes a
  derivation. The proof is by induction on `f`, and the lemmas of `Lpl/HilbertLemmas.lean` are
  exactly the cases of `¬` and `→`.
* **`eliminate`**: a variable can be removed from the assumptions when the conclusion follows
  both from it and from its negation (proof by cases, `imp_cases`).
* **`completeness`**: every tautology built from `→` and `¬` is provable. With soundness,
  **`provable_iff_tautology`**: for such formulas, provable and tautology are the same thing.
* **`Provable.subst`**: substituting formulas into a provable formula keeps it provable. So
  (**`completeness_subst`**) every substitution instance of such a tautology is provable, even
  when the substituted formulas use `∧` and `∨`. Example: **`peirce`**,
  `⊢ ((A → B) → A) → A` for all formulas `A`, `B`.

Standard axioms only.
-/

namespace Ant

/-- `f` uses only variables, `¬` and `→`. -/
def Form.ImpNeg : Form → Prop
  | .var _ => True
  | .neg f => f.ImpNeg
  | .and _ _ => False
  | .or _ _ => False
  | .imp f g => f.ImpNeg ∧ g.ImpNeg

/-- The variables of a formula. -/
def Form.vars : Form → Finset ℕ
  | .var n => {n}
  | .neg f => f.vars
  | .and f g => f.vars ∪ g.vars
  | .or f g => f.vars ∪ g.vars
  | .imp f g => f.vars ∪ g.vars

/-- `f` if it is true under `x`, `¬f` if it is false. -/
def Form.signed (x : ℕ → Bool) (f : Form) : Form := if f.eval x then f else .neg f

/-- The literal of the variable `n` under `x`: `n` if `x n` is true, `¬n` if it is false. -/
def lit (x : ℕ → Bool) (n : ℕ) : Form := (Form.var n).signed x

/-- The literals under `x` of the variables in `S`. -/
def lits (x : ℕ → Bool) (S : Finset ℕ) : Set Form := lit x '' ↑S

/-- **Kalmár's lemma.** For a formula `f` built from `→` and `¬`, and any assumptions `Γ` that
include the literals of `f`'s variables under `x`: `Γ ⊢ f` if `f` is true under `x`, and
`Γ ⊢ ¬f` if it is false. -/
theorem kalmar (x : ℕ → Bool) (Γ : Set Form) : ∀ (f : Form), f.ImpNeg →
    (∀ n ∈ f.vars, lit x n ∈ Γ) → Derives Γ (f.signed x)
  | .var n, _, h => Derives.hyp (h n (by simp [Form.vars]))
  | .neg f, hf, h => by
    have ih := kalmar x Γ f hf (by simpa [Form.vars] using h)
    cases hfx : f.eval x
    · -- `f` false: `¬f` is already derived, and it is `¬f` signed
      have ih' : Derives Γ (.neg f) := by simpa [Form.signed, hfx] using ih
      simpa [Form.signed, Form.eval, hfx] using ih'
    · -- `f` true: `¬f` is false, its signed form is `¬¬f`
      have ih' : Derives Γ f := by simpa [Form.signed, hfx] using ih
      simpa [Form.signed, Form.eval, hfx] using ih'.mpp (dn_intro f)
  | .imp f g, hfg, h => by
    have ihf := kalmar x Γ f hfg.1 (fun n hn => h n (by simp [Form.vars, hn]))
    have ihg := kalmar x Γ g hfg.2 (fun n hn => h n (by simp [Form.vars, hn]))
    cases hfx : f.eval x
    · -- `f` false: `¬f → (f → g)`
      have hf' : Derives Γ (.neg f) := by simpa [Form.signed, hfx] using ihf
      simpa [Form.signed, Form.eval, hfx] using hf'.mpp (neg_imp_any f g)
    · have hf' : Derives Γ f := by simpa [Form.signed, hfx] using ihf
      cases hgx : g.eval x
      · -- `f` true, `g` false: `f → (¬g → ¬(f → g))`
        have hg' : Derives Γ (.neg g) := by simpa [Form.signed, hgx] using ihg
        simpa [Form.signed, Form.eval, hfx, hgx] using hg'.mp (hf'.mpp (imp_neg_imp f g))
      · -- `g` true: `g → (f → g)` (K)
        have hg' : Derives Γ g := by simpa [Form.signed, hgx] using ihg
        simpa [Form.signed, Form.eval, hfx, hgx] using hg'.mp (Derives.K Γ g f)

/-- Kalmár's lemma in the textbook form: the literals of `f`'s variables derive `f` signed. -/
theorem kalmar_lits (x : ℕ → Bool) {f : Form} (hf : f.ImpNeg) :
    Derives (lits x f.vars) (f.signed x) :=
  kalmar x _ f hf (fun n hn => ⟨n, hn, rfl⟩)

/-- **Removing a variable from the assumptions.** If `f` follows from the literals of
`insert n S` under every assignment, it follows from the literals of `S` alone: setting `n`
true and false gives `n → f` and `¬n → f`, and proof by cases gives `f`. -/
theorem eliminate {f : Form} {n : ℕ} {S : Finset ℕ} (hn : n ∉ S)
    (h : ∀ x, Derives (lits x (insert n S)) f) (x : ℕ → Bool) : Derives (lits x S) f := by
  -- the literals with `n` set to `b`: the literal of `n`, and those of `S` as before
  have key : ∀ b : Bool, Derives (insert (lit (Function.update x n b) n) (lits x S)) f := by
    intro b
    refine (h (Function.update x n b)).weaken ?_
    rintro _ ⟨m, hm, rfl⟩
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact Set.mem_insert _ _
    · have hmn : m ≠ n := fun e => hn (e ▸ hm)
      refine Set.mem_insert_of_mem _ ⟨m, hm, ?_⟩
      simp only [lit, Form.signed, Form.eval, Function.update_of_ne hmn]
      rfl
  have h1 := deduction (key true)
  have h0 := deduction (key false)
  simp only [lit, Form.signed, Form.eval, Function.update_self] at h1 h0
  exact h0.mp (h1.mpp (imp_cases _ _))

/-- If `f` follows from the literals of `S` under every assignment, it is provable. -/
theorem provable_of_lits {f : Form} (S : Finset ℕ) (h : ∀ x, Derives (lits x S) f) :
    Provable f := by
  induction S using Finset.induction_on with
  | empty =>
    rw [← derives_empty_iff]
    simpa [lits] using h (fun _ => true)
  | insert n S hn ih => exact ih (eliminate hn h)

/-- **Completeness**: every tautology built from `→` and `¬` is provable. -/
theorem completeness {f : Form} (hf : f.ImpNeg) (ht : ∀ x, f.eval x = true) : Provable f :=
  provable_of_lits f.vars fun x => by
    simpa [Form.signed, ht x] using kalmar_lits x hf

/-- **Provable = tautology**, for formulas built from `→` and `¬`. -/
theorem provable_iff_tautology {f : Form} (hf : f.ImpNeg) :
    Provable f ↔ ∀ x, f.eval x = true :=
  ⟨soundness, completeness hf⟩

/-! ## Substitution instances -/

/-- Substituting into an axiom instance gives an axiom instance. -/
theorem schema_subst_subst (k : Fin 3) (a b c : Form) (σ : ℕ → Form) :
    ((schema k).subst (sub3 a b c)).subst σ =
      (schema k).subst (sub3 (a.subst σ) (b.subst σ) (c.subst σ)) := by
  fin_cases k <;> simp [schema, axK, axS, axCP, fA, fB, fC, Form.subst, sub3]

/-- **Substitution**: substituting formulas for the variables of a provable formula gives a
provable formula. Substitute into every line of its proof. -/
theorem Provable.subst {f : Form} (h : Provable f) (σ : ℕ → Form) : Provable (f.subst σ) := by
  induction h with
  | ax k a b c => rw [schema_subst_subst]; exact Provable.ax k _ _ _
  | mp _ _ ihp ihpq => exact Provable.mp ihp ihpq

/-- **Completeness for instances**: substituting any formulas, which may use `∧` and `∨`, into a
tautology built from `→` and `¬` gives a provable formula. -/
theorem completeness_subst {f : Form} (hf : f.ImpNeg) (ht : ∀ x, f.eval x = true)
    (σ : ℕ → Form) : Provable (f.subst σ) :=
  (completeness hf ht).subst σ

/-- **Peirce's law**, `⊢ ((A → B) → A) → A` for all formulas `A`, `B`: a tautology whose direct
proof in this system is awkward, here by completeness and substitution. -/
theorem peirce (A B : Form) : Provable (.imp (.imp (.imp A B) A) A) := by
  have h := completeness_subst (f := .imp (.imp (.imp fA fB) fA) fA)
    (by simp [Form.ImpNeg, fA, fB])
    (by intro x; simp only [Form.eval, fA, fB]; cases x 0 <;> cases x 1 <;> rfl) (sub3 A B A)
  simpa [Form.subst, sub3, fA, fB] using h

end Ant
