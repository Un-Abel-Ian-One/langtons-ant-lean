import Lpl.StrongCompleteness
import Mathlib.Topology.Compactness.Compact

/-!
# Compactness, and strong completeness for any set of assumptions

Assignments `x : ℕ → Bool` are the points of the **Cantor space**: the product of countably
many copies of the two-point discrete space `Bool`. By Tychonoff's theorem (`Pi.compactSpace`)
it is compact.

* **`Form.continuous_eval`**: a formula's truth value depends continuously on the assignment (it
  reads only finitely many variables), so the assignments making it true form a closed set
  (`isClosed_true`).
* **`compactness_sat`** (the compactness theorem): if every finite part of `Γ` can be made true,
  all of `Γ` can be made true at once. Closed sets in a compact space with the finite
  intersection property have a common point (`IsCompact.inter_iInter_nonempty`).
* **`compactness`**: if `f` follows from `Γ`, it follows from finitely many formulas of `Γ`.
* **`strong_completeness`**: so if `f` follows from `Γ`, it can be derived from `Γ`, for **any**
  set of assumptions, finite or infinite (every formula translated, `Form.tr`).
* **`derives_iff_entails`**: with strong soundness, `Γ ⊢ f ↔ Γ ⊨ f` for every set `Γ` and
  every formula `f`; **`derives_iff_entails_impNeg`**: for formulas built from `→` and `¬`, as
  they stand.

Standard axioms only.
-/

namespace Ant

/-- **A formula's truth value depends continuously on the assignment.** -/
theorem Form.continuous_eval : ∀ f : Form, Continuous fun x : ℕ → Bool => f.eval x
  | .var n => continuous_apply n
  | .neg f => (continuous_of_discreteTopology (f := not)).comp f.continuous_eval
  | .and f g => (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp
      (f.continuous_eval.prodMk g.continuous_eval)
  | .or f g => (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 || p.2)).comp
      (f.continuous_eval.prodMk g.continuous_eval)
  | .imp f g => (continuous_of_discreteTopology (f := fun p : Bool × Bool => !p.1 || p.2)).comp
      (f.continuous_eval.prodMk g.continuous_eval)

/-- The assignments making `f` true form a closed set. -/
theorem isClosed_true (f : Form) : IsClosed {x : ℕ → Bool | f.eval x = true} :=
  (isClosed_discrete {true}).preimage f.continuous_eval

/-- The assignments making `f` false form a closed set. -/
theorem isClosed_false (f : Form) : IsClosed {x : ℕ → Bool | f.eval x = false} :=
  (isClosed_discrete {false}).preimage f.continuous_eval

/-- **The compactness theorem**: if every finite list of formulas from `Γ` can be made true by
some assignment, one assignment makes all of `Γ` true. -/
theorem compactness_sat {Γ : Set Form}
    (h : ∀ L : List Form, (∀ g ∈ L, g ∈ Γ) → ∃ x : ℕ → Bool, ∀ g ∈ L, g.eval x = true) :
    ∃ x : ℕ → Bool, ∀ g ∈ Γ, g.eval x = true := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.inter_iInter_nonempty
    (fun g : Γ => {x : ℕ → Bool | g.1.eval x = true}) (fun g => isClosed_true g.1) (fun u => by
      obtain ⟨x, hx⟩ := h (u.toList.map Subtype.val) (by
        intro g hg
        obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
        exact g'.2)
      exact ⟨x, Set.mem_univ _, Set.mem_iInter₂.2 fun g hg =>
        hx g.1 (List.mem_map_of_mem (Finset.mem_toList.2 hg))⟩)
  exact ⟨x, fun g hg => Set.mem_iInter.1 hx ⟨g, hg⟩⟩

/-- **Compactness for consequence**: what follows from `Γ` follows from finitely many formulas
of `Γ`. -/
theorem compactness {Γ : Set Form} {f : Form} (h : Entails Γ f) :
    ∃ L : List Form, (∀ g ∈ L, g ∈ Γ) ∧ Entails {g | g ∈ L} f := by
  by_contra hne
  push Not at hne
  obtain ⟨x, hxf, hx⟩ := (isClosed_false f).isCompact.inter_iInter_nonempty
    (fun g : Γ => {x : ℕ → Bool | g.1.eval x = true}) (fun g => isClosed_true g.1) (fun u => by
      have hu := hne (u.toList.map Subtype.val) (by
        intro g hg
        obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
        exact g'.2)
      unfold Entails at hu
      push Not at hu
      obtain ⟨x, hx, hfx⟩ := hu
      exact ⟨x, by simpa using hfx, Set.mem_iInter₂.2 fun g hg =>
        hx g.1 (List.mem_map_of_mem (Finset.mem_toList.2 hg))⟩)
  have h1 : f.eval x = true := h x fun g hg => Set.mem_iInter.1 hx ⟨g, hg⟩
  have h2 : f.eval x = false := hxf
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- **Strong completeness**: if `f` follows from `Γ`, any set of formulas, then (translated)
`f` can be derived from `Γ`. -/
theorem strong_completeness {Γ : Set Form} {f : Form} (h : Entails Γ f) :
    Derives (Form.tr '' Γ) f.tr := by
  obtain ⟨L, hL, hLf⟩ := compactness h
  exact derives_of_entails_list (fun g hg => ⟨g, hL g hg, rfl⟩) hLf

/-- **Derivable = follows**, for every set of assumptions and every formula, translated. -/
theorem derives_iff_entails (Γ : Set Form) (f : Form) :
    Derives (Form.tr '' Γ) f.tr ↔ Entails Γ f :=
  ⟨entails_of_derives_tr, strong_completeness⟩

/-- **Derivable = follows**, for formulas built from `→` and `¬`, as they stand: `Γ ⊢ f ↔ Γ ⊨ f`
for every set `Γ` of them. -/
theorem derives_iff_entails_impNeg {Γ : Set Form} (hΓi : ∀ g ∈ Γ, g.ImpNeg) {f : Form}
    (hf : f.ImpNeg) : Derives Γ f ↔ Entails Γ f := by
  rw [← derives_iff_entails Γ f, tr_image_of_impNeg hΓi, f.tr_of_impNeg hf]

end Ant
