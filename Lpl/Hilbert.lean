import Lpl.Axioms
import Mathlib.Tactic.FinCases

/-!
# A Hilbert system, and the first lemma `A → A`

The axioms of `Lpl/Axioms.lean` become **schemas**: any formulas may be substituted for `A`, `B`,
`C`. With the single rule **modus ponens** (from `P` and `P → Q`, conclude `Q`), the schemas K,
S and CP form Łukasiewicz's standard system for `→` and `¬`.

* `Form.subst`: substitution. `Provable`: the formulas derivable from instances of K, S, CP by
  modus ponens.
* `checkDeriv`: a Boolean **derivation checker**. A derivation is a list of lines; each line is
  a formula with its justification, either an axiom instance (which schema, and what is
  substituted) or modus ponens from two earlier lines. `checkDeriv_sound`: every line of a
  checked derivation is provable.
* **`soundness`**: every provable formula is a tautology, so (`provable_collapses`) every lemma,
  like every axiom, collapses to the trivial checker "true".
* **`idDeriv_checks`**: the classic 5-line derivation of `A → A`, checked by the kernel.
  **`provable_id`**: and the general lemma `⊢ P → P` for every formula `P`.
* `id_fingerprint`: the statement `A → A` has the route fingerprint `[1, 3]`, the same as
  `¬¬A → A`: as statements, the two look alike to the ant.

Standard axioms only.
-/

namespace Ant

deriving instance DecidableEq for Form

/-! ## Substitution and provability -/

/-- Substitute formulas for variables. -/
def Form.subst (σ : ℕ → Form) : Form → Form
  | .var n => σ n
  | .neg f => .neg (f.subst σ)
  | .and f g => .and (f.subst σ) (g.subst σ)
  | .or f g => .or (f.subst σ) (g.subst σ)
  | .imp f g => .imp (f.subst σ) (g.subst σ)

theorem eval_subst (σ : ℕ → Form) (x : ℕ → Bool) : ∀ f : Form,
    (f.subst σ).eval x = f.eval (fun n => (σ n).eval x)
  | .var _ => rfl
  | .neg f => by simp only [Form.subst, Form.eval, eval_subst σ x f]
  | .and f g => by simp only [Form.subst, Form.eval, eval_subst σ x f, eval_subst σ x g]
  | .or f g => by simp only [Form.subst, Form.eval, eval_subst σ x f, eval_subst σ x g]
  | .imp f g => by simp only [Form.subst, Form.eval, eval_subst σ x f, eval_subst σ x g]

/-- Substitute `a, b, c` for `A, B, C` (variables 0, 1, 2). -/
def sub3 (a b c : Form) : ℕ → Form := fun n => if n = 0 then a else if n = 1 then b else
  if n = 2 then c else .var n

/-- The three schemas: K, S, CP. -/
def schema : Fin 3 → Form
  | 0 => axK
  | 1 => axS
  | 2 => axCP

/-- **Provability** in the Hilbert system. -/
inductive Provable : Form → Prop
  | ax (k : Fin 3) (a b c : Form) : Provable ((schema k).subst (sub3 a b c))
  | mp {p q : Form} : Provable p → Provable (.imp p q) → Provable q

/-! ## Soundness -/

theorem schema_taut : ∀ (k : Fin 3) (x : ℕ → Bool), (schema k).eval x = true := by
  intro k x
  fin_cases k <;>
    simp only [schema, axK, axS, axCP, fA, fB, fC, Form.eval] <;>
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- **Soundness**: every provable formula is a tautology. -/
theorem soundness {f : Form} (h : Provable f) : ∀ x, f.eval x = true := by
  induction h with
  | ax k a b c => intro x; rw [eval_subst]; exact schema_taut k _
  | mp _ _ ihp ihpq =>
    intro x
    have h1 := ihp x
    have h2 := ihpq x
    simp only [Form.eval, h1, Bool.not_true, Bool.false_or] at h2
    exact h2

/-- **Every lemma collapses to the trivial checker "true"**, like every axiom. -/
theorem provable_collapses {f : Form} (h : Provable f) :
    f.checker.memCollapse (fun _ => none) = .leaf true :=
  (tautology_iff_memCollapse f).1 (soundness h)

/-! ## Derivations and their checker -/

/-- How a line is justified: an axiom instance, or modus ponens from lines `i` (`P`) and `j`
(`P → Q`). -/
inductive Just
  | ax (k : Fin 3) (a b c : Form)
  | mp (i j : ℕ)

/-- Is line `f` justified, given the earlier lines? -/
def lineOK (prev : List Form) (f : Form) : Just → Bool
  | .ax k a b c => decide (f = (schema k).subst (sub3 a b c))
  | .mp i j =>
    match prev[i]?, prev[j]? with
    | some p, some pq => decide (pq = .imp p f)
    | _, _ => false

/-- **The derivation checker**: every line is justified by axioms or by earlier lines. -/
def checkDeriv : List Form → List (Form × Just) → Bool
  | _, [] => true
  | prev, (f, j) :: rest => lineOK prev f j && checkDeriv (prev ++ [f]) rest

/-- **Every line of a checked derivation is provable.** -/
theorem checkDeriv_sound : ∀ (prev : List Form) (d : List (Form × Just)),
    (∀ p ∈ prev, Provable p) → checkDeriv prev d = true → ∀ f ∈ d.map Prod.fst, Provable f
  | _, [], _, _ => by simp
  | prev, (f, j) :: rest, hprev, h => by
    simp only [checkDeriv, Bool.and_eq_true] at h
    obtain ⟨hline, hrest⟩ := h
    have hf : Provable f := by
      cases j with
      | ax k a b c =>
        simp only [lineOK, decide_eq_true_eq] at hline
        rw [hline]; exact Provable.ax k a b c
      | mp i j =>
        simp only [lineOK] at hline
        split at hline
        · rename_i p pq hp hpq
          simp only [decide_eq_true_eq] at hline
          subst hline
          exact Provable.mp (hprev p (List.mem_of_getElem? hp)) (hprev _ (List.mem_of_getElem? hpq))
        · exact absurd hline (by simp)
    intro g hg
    simp only [List.map_cons, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf
    · exact checkDeriv_sound (prev ++ [f]) rest (fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact hprev p hp
        · rw [List.mem_singleton] at hp; rw [hp]; exact hf) hrest g hg

/-! ## The first lemma: `A → A` -/

/-- The classic derivation of `P → P`:
1. `(P → ((P → P) → P)) → ((P → (P → P)) → (P → P))`   (S, with `P`, `P → P`, `P`)
2. `P → ((P → P) → P)`                                  (K, with `P`, `P → P`)
3. `(P → (P → P)) → (P → P)`                            (modus ponens, 2 and 1)
4. `P → (P → P)`                                        (K, with `P`, `P`)
5. `P → P`                                              (modus ponens, 4 and 3) -/
def idDeriv (P : Form) : List (Form × Just) :=
  [(.imp (.imp P (.imp (.imp P P) P)) (.imp (.imp P (.imp P P)) (.imp P P)),
      .ax 1 P (.imp P P) P),
    (.imp P (.imp (.imp P P) P), .ax 0 P (.imp P P) P),
    (.imp (.imp P (.imp P P)) (.imp P P), .mp 1 0),
    (.imp P (.imp P P), .ax 0 P P P),
    (.imp P P, .mp 3 2)]

/-- **The derivation of `A → A` is checked by the kernel.** -/
theorem idDeriv_checks : checkDeriv [] (idDeriv fA) = true := by decide

theorem provable_A_imp_A : Provable (.imp fA fA) :=
  checkDeriv_sound [] (idDeriv fA) (by simp) idDeriv_checks _ (by simp [idDeriv])

/-- **The lemma `⊢ P → P`, for every formula `P`.** -/
theorem provable_id (P : Form) : Provable (.imp P P) := by
  have h1 : Provable (.imp (.imp P (.imp (.imp P P) P)) (.imp (.imp P (.imp P P)) (.imp P P))) :=
    Provable.ax 1 P (.imp P P) P
  have h2 : Provable (.imp P (.imp (.imp P P) P)) := Provable.ax 0 P (.imp P P) P
  have h4 : Provable (.imp P (.imp P P)) := Provable.ax 0 P P P
  exact Provable.mp h4 (Provable.mp h2 h1)

/-- The statement `A → A` has route fingerprint `[1, 3]`, the same as `¬¬A → A`. -/
theorem id_fingerprint : routeTurns (.imp fA fA) = [1, 3] ∧ routeTurns axDN = [1, 3] := by
  decide +kernel

end Ant
