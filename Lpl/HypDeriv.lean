import Lpl.Deduction

/-!
# Derivations from assumptions, as data

The first step towards a verified prover. `Derives Γ f` (`Lpl/Deduction.lean`) says that a
derivation of `f` from the assumptions `Γ` *exists*; a prover has to *build* one. Here a
derivation from assumptions is data, a list of lines that a Boolean function checks, as
`checkDeriv` does for derivations without assumptions (`Lpl/Hilbert.lean`).

* `HJust`: how a line is justified: an axiom instance, an **assumption** from the list `Γ`, or
  modus ponens from two earlier lines.
* `checkFrom Γ`: the checker. **`checkFrom_sound`**: every line of a checked derivation is
  derivable from `Γ`.
* Bridges to `checkDeriv`: a derivation without assumptions is checked the same way by both
  (**`checkFrom_toH`**), so the lemma derivations already written can be used inside derivations
  from assumptions; and a derivation that `checkFrom []` accepts is accepted by `checkDeriv`
  (**`checkDeriv_of_checkFrom_nil`**), so what a prover builds can be checked by the original
  checker, and by the ant.

Standard axioms only.
-/

namespace Ant

/-- How a line of a derivation from assumptions is justified: an axiom instance, an assumption,
or modus ponens from lines `i` (`P`) and `j` (`P → Q`). -/
inductive HJust
  | ax (k : Fin 3) (a b c : Form)
  | hyp
  | mp (i j : ℕ)
  deriving DecidableEq

/-- Is line `f` justified, given the assumptions `Γ` and the earlier lines? -/
def hlineOK (Γ prev : List Form) (f : Form) : HJust → Bool
  | .ax k a b c => decide (f = (schema k).subst (sub3 a b c))
  | .hyp => decide (f ∈ Γ)
  | .mp i j =>
    match prev[i]?, prev[j]? with
    | some p, some pq => decide (pq = .imp p f)
    | _, _ => false

/-- **The checker for derivations from assumptions `Γ`**: every line is an axiom instance, an
assumption, or follows from earlier lines by modus ponens. -/
def checkFrom (Γ : List Form) : List Form → List (Form × HJust) → Bool
  | _, [] => true
  | prev, (f, j) :: rest => hlineOK Γ prev f j && checkFrom Γ (prev ++ [f]) rest

/-- **Every line of a checked derivation follows from the assumptions.** -/
theorem checkFrom_sound (Γ : List Form) : ∀ (prev : List Form) (d : List (Form × HJust)),
    (∀ p ∈ prev, Derives {g | g ∈ Γ} p) → checkFrom Γ prev d = true →
    ∀ f ∈ d.map Prod.fst, Derives {g | g ∈ Γ} f
  | _, [], _, _ => by simp
  | prev, (f, j) :: rest, hprev, h => by
    simp only [checkFrom, Bool.and_eq_true] at h
    obtain ⟨hline, hrest⟩ := h
    have hf : Derives {g | g ∈ Γ} f := by
      cases j with
      | ax k a b c =>
        simp only [hlineOK, decide_eq_true_eq] at hline
        rw [hline]; exact Derives.ax k a b c
      | hyp =>
        simp only [hlineOK, decide_eq_true_eq] at hline
        exact Derives.hyp hline
      | mp i j =>
        simp only [hlineOK] at hline
        split at hline
        · rename_i p pq hp hpq
          simp only [decide_eq_true_eq] at hline
          subst hline
          exact Derives.mp (hprev p (List.mem_of_getElem? hp))
            (hprev _ (List.mem_of_getElem? hpq))
        · exact absurd hline (by simp)
    intro g hg
    simp only [List.map_cons, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf
    · exact checkFrom_sound Γ (prev ++ [f]) rest (fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact hprev p hp
        · rw [List.mem_singleton] at hp; rw [hp]; exact hf) hrest g hg

/-- The last line of a checked derivation from `Γ` follows from `Γ`. -/
theorem derives_of_checkFrom {Γ : List Form} {d : List (Form × HJust)} {f : Form}
    (h : checkFrom Γ [] d = true) (hf : f ∈ d.map Prod.fst) : Derives {g | g ∈ Γ} f :=
  checkFrom_sound Γ [] d (by simp) h f hf

/-! ## Bridges to `checkDeriv` -/

/-- A justification without assumptions, as one with. -/
def Just.toH : Just → HJust
  | .ax k a b c => .ax k a b c
  | .mp i j => .mp i j

/-- A justification with assumptions, as one without. An assumption has no counterpart; it
becomes a modus ponens step that never checks, which is harmless, since with no assumptions an
assumption line never checks either (`checkDeriv_of_checkFrom_nil`). -/
def HJust.toJust : HJust → Just
  | .ax k a b c => .ax k a b c
  | .hyp => .mp 0 0
  | .mp i j => .mp i j

/-- **A derivation without assumptions is checked the same way by both checkers**, whatever the
assumptions: so the lemma derivations already written can be used inside derivations from
assumptions. -/
theorem checkFrom_toH (Γ : List Form) : ∀ (prev : List Form) (d : List (Form × Just)),
    checkFrom Γ prev (d.map fun l => (l.1, l.2.toH)) = checkDeriv prev d
  | _, [] => rfl
  | prev, (f, j) :: rest => by
    simp only [List.map_cons, checkFrom, checkDeriv, checkFrom_toH Γ (prev ++ [f]) rest]
    congr 1
    cases j <;> rfl

/-- **What `checkFrom []` accepts, `checkDeriv` accepts**: a derivation built from no
assumptions passes the original checker (and so can be checked by the ant). -/
theorem checkDeriv_of_checkFrom_nil : ∀ (prev : List Form) (d : List (Form × HJust)),
    checkFrom [] prev d = true → checkDeriv prev (d.map fun l => (l.1, l.2.toJust)) = true
  | _, [], _ => rfl
  | prev, (f, j) :: rest, h => by
    simp only [checkFrom, Bool.and_eq_true] at h
    simp only [List.map_cons, checkDeriv, Bool.and_eq_true]
    refine ⟨?_, checkDeriv_of_checkFrom_nil (prev ++ [f]) rest h.2⟩
    have hl := h.1
    cases j with
    | ax k a b c => exact hl
    | hyp => simp [hlineOK] at hl
    | mp i j => exact hl

/-! ## An example -/

/-- From `A` and `A → B`, derive `B → A` and `B`. -/
def exampleFrom : List (Form × HJust) :=
  [(fA, .hyp),
   (.imp fA fB, .hyp),
   (fB, .mp 0 1),
   (.imp fA (.imp fB fA), .ax 0 fA fB fA),
   (.imp fB fA, .mp 0 3)]

theorem exampleFrom_checks : checkFrom [fA, .imp fA fB] [] exampleFrom = true := by decide

end Ant
