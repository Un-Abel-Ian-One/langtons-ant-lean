import Lpl.DeduceProg
import Lpl.LemmaProofs

/-!
# Building derivations: substitution, pasting, and a small toolkit

The prover builds derivations out of pieces: assumptions, axiom instances, instances of the
lemma derivations already written (`Lpl/ProofSearch.lean`, `Lpl/LemmaProofs.lean`), modus
ponens, and the deduction program (`Lpl/DeduceProg.lean`). This file gives each piece, with its
correctness, so that later code never handles line numbers.

* **Substitution** (`checkDeriv_subst`): substituting formulas for the variables of a checked
  derivation, in every line and every axiom instance, gives a checked derivation. One
  derivation of `A → ¬¬A` thus serves for every formula in place of `A`.
* **Pasting** (`checkFrom_shift`): a derivation can be placed after other lines, with its
  references to earlier lines moved along.
* **`Proves Γ d f`**: `d` is a derivation from `Γ`, accepted by `checkFrom Γ`, whose last line is
  `f`. The toolkit: `Proves.hyp`, `Proves.ax`, `Proves.mp` (modus ponens of two derivations,
  pasted one after the other), `Proves.deduce`, `Proves.mono` (more assumptions), and the lemma
  instances `dnIntroD`, `negImpAnyD`, `impNegImpD`, `impCasesD`. `Proves.derives`: what is
  proved follows from `Γ`; `Proves.toCheckDeriv`: with no assumptions, the original checker
  `checkDeriv` (and so the ant) accepts the derivation.

Standard axioms only.
-/

namespace Ant

/-! ## Substitution into derivations -/

/-- Substitute into a justification: the formulas of an axiom instance. -/
def Just.subst (σ : ℕ → Form) : Just → Just
  | .ax k a b c => .ax k (a.subst σ) (b.subst σ) (c.subst σ)
  | .mp i j => .mp i j

/-- Substitute into every line of a derivation. -/
def substDeriv (σ : ℕ → Form) (d : List (Form × Just)) : List (Form × Just) :=
  d.map fun l => (l.1.subst σ, l.2.subst σ)

/-- Substituting into an instance of a schema gives an instance of the same schema. -/
theorem schema_subst_subst (k : Fin 3) (a b c : Form) (σ : ℕ → Form) :
    ((schema k).subst (sub3 a b c)).subst σ =
      (schema k).subst (sub3 (a.subst σ) (b.subst σ) (c.subst σ)) := by
  fin_cases k <;> simp [schema, axK, axS, axCP, fA, fB, fC, Form.subst, sub3]

/-- **Substitution keeps derivations checked.** -/
theorem checkDeriv_subst (σ : ℕ → Form) : ∀ (prev : List Form) (d : List (Form × Just)),
    checkDeriv prev d = true →
    checkDeriv (prev.map (Form.subst σ)) (substDeriv σ d) = true
  | _, [], _ => rfl
  | prev, (f, j) :: rest, h => by
    simp only [checkDeriv, Bool.and_eq_true] at h
    simp only [substDeriv, List.map_cons, checkDeriv, Bool.and_eq_true]
    refine ⟨?_, by simpa [substDeriv] using checkDeriv_subst σ (prev ++ [f]) rest h.2⟩
    have hl := h.1
    cases j with
    | ax k a b c =>
      simp only [lineOK, decide_eq_true_eq] at hl
      simp only [Just.subst, lineOK, decide_eq_true_eq, hl, schema_subst_subst]
    | mp i j =>
      simp only [lineOK] at hl
      split at hl
      · rename_i p pq hp hpq
        simp only [decide_eq_true_eq] at hl
        subst hl
        simp [Just.subst, lineOK, List.getElem?_map, hp, hpq, Form.subst]
      · exact absurd hl (by simp)

/-! ## Pasting: moving a derivation along -/

/-- Move the references of a justification `n` lines along. -/
def HJust.shift (n : ℕ) : HJust → HJust
  | .ax k a b c => .ax k a b c
  | .hyp => .hyp
  | .mp i j => .mp (i + n) (j + n)

/-- Move a derivation `n` lines along. -/
def shiftD (n : ℕ) (d : List (Form × HJust)) : List (Form × HJust) :=
  d.map fun l => (l.1, l.2.shift n)

theorem shiftD_fst (n : ℕ) (d : List (Form × HJust)) :
    (shiftD n d).map Prod.fst = d.map Prod.fst := by
  simp [shiftD]

theorem shiftD_length (n : ℕ) (d : List (Form × HJust)) : (shiftD n d).length = d.length := by
  simp [shiftD]

/-- **Pasting**: a checked derivation, moved along by the length of `out`, checks after `out`. -/
theorem checkFrom_shift (Γ out : List Form) : ∀ (prev : List Form) (d : List (Form × HJust)),
    checkFrom Γ prev d = true → checkFrom Γ (out ++ prev) (shiftD out.length d) = true
  | _, [], _ => rfl
  | prev, (f, j) :: rest, h => by
    simp only [checkFrom, Bool.and_eq_true] at h
    simp only [shiftD, List.map_cons, checkFrom, Bool.and_eq_true]
    refine ⟨?_, by simpa [shiftD, List.append_assoc] using
      checkFrom_shift Γ out (prev ++ [f]) rest h.2⟩
    have hl := h.1
    cases j with
    | ax k a b c => exact hl
    | hyp => exact hl
    | mp i j =>
      simp only [HJust.shift, hlineOK]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        Nat.add_sub_cancel, Nat.add_sub_cancel]
      exact hl

/-- **More assumptions never hurt.** -/
theorem checkFrom_mono {Γ Δ : List Form} (hΓΔ : ∀ f ∈ Γ, f ∈ Δ) :
    ∀ (prev : List Form) (d : List (Form × HJust)),
    checkFrom Γ prev d = true → checkFrom Δ prev d = true
  | _, [], _ => rfl
  | prev, (f, j) :: rest, h => by
    simp only [checkFrom, Bool.and_eq_true] at h ⊢
    refine ⟨?_, checkFrom_mono hΓΔ _ rest h.2⟩
    have hl := h.1
    cases j with
    | ax k a b c => exact hl
    | hyp =>
      simp only [hlineOK, decide_eq_true_eq] at hl ⊢
      exact hΓΔ f hl
    | mp i j => exact hl

/-! ## The toolkit -/

/-- `d` is a derivation from `Γ`, accepted by `checkFrom Γ`, whose last line is `f`. -/
def Proves (Γ : List Form) (d : List (Form × HJust)) (f : Form) : Prop :=
  checkFrom Γ [] d = true ∧ (d.map Prod.fst).getLast? = some f

/-- An assumption. -/
theorem Proves.hyp {Γ : List Form} {f : Form} (h : f ∈ Γ) : Proves Γ [(f, .hyp)] f := by
  simp [Proves, checkFrom, hlineOK, h]

/-- An axiom instance. -/
theorem Proves.ax (Γ : List Form) (k : Fin 3) (a b c : Form) :
    Proves Γ [((schema k).subst (sub3 a b c), .ax k a b c)] ((schema k).subst (sub3 a b c)) := by
  simp [Proves, checkFrom, hlineOK]

/-- **Modus ponens of two derivations**: `d₁`, then `d₂` moved along, then `q`. -/
def mpD (d₁ d₂ : List (Form × HJust)) (q : Form) : List (Form × HJust) :=
  d₁ ++ shiftD d₁.length d₂ ++ [(q, .mp (d₁.length - 1) (d₁.length + d₂.length - 1))]

theorem Proves.mp {Γ : List Form} {d₁ d₂ : List (Form × HJust)} {p q : Form}
    (h₁ : Proves Γ d₁ p) (h₂ : Proves Γ d₂ (.imp p q)) : Proves Γ (mpD d₁ d₂ q) q := by
  obtain ⟨c₁, l₁⟩ := h₁
  obtain ⟨c₂, l₂⟩ := h₂
  have n₁ : d₁.length ≠ 0 := by
    intro h0; rw [List.length_eq_zero_iff.1 h0] at l₁; cases l₁
  have n₂ : d₂.length ≠ 0 := by
    intro h0; rw [List.length_eq_zero_iff.1 h0] at l₂; cases l₂
  rw [List.getLast?_eq_getElem?] at l₁ l₂
  simp only [List.length_map] at l₁ l₂
  refine ⟨?_, by simp [mpD]⟩
  simp only [mpD, List.append_assoc, checkFrom_append, Bool.and_eq_true]
  refine ⟨c₁, ?_, ?_⟩
  · have := checkFrom_shift Γ (d₁.map Prod.fst) [] d₂ c₂
    simpa using this
  · simp only [checkFrom, Bool.and_true, hlineOK, shiftD_fst, List.nil_append]
    rw [List.getElem?_append_left (by simp; omega), l₁,
      List.getElem?_append_right (by simp; omega), List.length_map,
      show d₁.length + d₂.length - 1 - d₁.length = d₂.length - 1 by omega, l₂]
    simp

/-- **Deduction**: an assumption `P` becomes the premise of an implication. -/
theorem Proves.deduce {Γ : List Form} {P f : Form} {d : List (Form × HJust)}
    (h : Proves (P :: Γ) d f) : Proves Γ (Ant.deduce P d) (.imp P f) :=
  ⟨deduce_checks h.1, deduce_last h.2⟩

/-- More assumptions. -/
theorem Proves.mono {Γ Δ : List Form} {d : List (Form × HJust)} {f : Form}
    (hΓΔ : ∀ g ∈ Γ, g ∈ Δ) (h : Proves Γ d f) : Proves Δ d f :=
  ⟨checkFrom_mono hΓΔ [] d h.1, h.2⟩

/-- What a derivation proves follows from its assumptions. -/
theorem Proves.derives {Γ : List Form} {d : List (Form × HJust)} {f : Form}
    (h : Proves Γ d f) : Derives {g | g ∈ Γ} f := by
  refine derives_of_checkFrom h.1 ?_
  exact List.mem_of_getLast? h.2

/-- **With no assumptions, the original checker accepts the derivation.** -/
theorem Proves.toCheckDeriv {d : List (Form × HJust)} {f : Form} (h : Proves [] d f) :
    checkDeriv [] (d.map fun l => (l.1, l.2.toJust)) = true ∧
      ((d.map fun l => (l.1, l.2.toJust)).map Prod.fst).getLast? = some f := by
  refine ⟨checkDeriv_of_checkFrom_nil [] d h.1, ?_⟩
  simpa [List.map_map] using h.2

/-! ## Instances of the lemma derivations -/

/-- A derivation without assumptions, as one with. -/
def toHD (d : List (Form × Just)) : List (Form × HJust) := d.map fun l => (l.1, l.2.toH)

/-- **An instance of a checked lemma derivation**, from any assumptions. -/
theorem Proves.ofLemma {d : List (Form × Just)} {f : Form} (hc : checkDeriv [] d = true)
    (hl : d.getLast?.map Prod.fst = some f) (σ : ℕ → Form) (Γ : List Form) :
    Proves Γ (toHD (substDeriv σ d)) (f.subst σ) := by
  refine ⟨?_, ?_⟩
  · rw [toHD, checkFrom_toH]
    simpa using checkDeriv_subst σ [] d hc
  · simp only [toHD, substDeriv, List.map_map, List.getLast?_map]
    cases hd : d.getLast? with
    | none => rw [hd] at hl; cases hl
    | some l =>
      rw [hd] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      subst hl
      rfl

/-- `a → ¬¬a`. -/
def dnIntroD (a : Form) : List (Form × HJust) := toHD (substDeriv (sub3 a a a) dnIntroOpt)

theorem dnIntroD_proves (Γ : List Form) (a : Form) :
    Proves Γ (dnIntroD a) (.imp a (.neg (.neg a))) :=
  Proves.ofLemma dnIntroOpt_checks.1 dnIntroOpt_checks.2.2 (sub3 a a a) Γ

/-- `¬a → (a → b)`. -/
def negImpAnyD (a b : Form) : List (Form × HJust) := toHD (substDeriv (sub3 a b b) negImpAnyOpt)

theorem negImpAnyD_proves (Γ : List Form) (a b : Form) :
    Proves Γ (negImpAnyD a b) (.imp (.neg a) (.imp a b)) :=
  Proves.ofLemma negImpAnyOpt_checks.1 negImpAnyOpt_checks.2.2 (sub3 a b b) Γ

/-- `a → (¬b → ¬(a → b))`. -/
def impNegImpD (a b : Form) : List (Form × HJust) := toHD (substDeriv (sub3 a b b) impNegImpOpt)

theorem impNegImpD_proves (Γ : List Form) (a b : Form) :
    Proves Γ (impNegImpD a b) (.imp a (.imp (.neg b) (.neg (.imp a b)))) :=
  Proves.ofLemma impNegImpOpt_checks.1 impNegImpOpt_checks.2.2 (sub3 a b b) Γ

/-- `(a → b) → ((¬a → b) → b)`: proof by cases. -/
def impCasesD (a b : Form) : List (Form × HJust) := toHD (substDeriv (sub3 a b b) impCasesOpt)

theorem impCasesD_proves (Γ : List Form) (a b : Form) :
    Proves Γ (impCasesD a b) (.imp (.imp a b) (.imp (.imp (.neg a) b) b)) :=
  Proves.ofLemma impCasesOpt_checks.1 impCasesOpt_checks.2.2 (sub3 a b b) Γ

end Ant
