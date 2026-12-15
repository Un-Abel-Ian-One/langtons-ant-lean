import Lpl.KalmarProg

/-!
# A verified prover for `→` and `¬`

Completeness (`Lpl/Kalmar.lean`) says every tautology built from `→` and `¬` is provable. Here
the proof becomes a program that **builds the proof**, and a theorem that it always works.

* **`tautD f rem x`**: split on the variables `rem` in turn. For the variable `n`, build the
  derivation with `n` true and the one with `n` false, each from the literals chosen so far;
  discharge the literal of `n` with the deduction program (`n → f`, `¬n → f`), and join the two
  by proof by cases, `(n → f) → ((¬n → f) → f)`. When no variable is left, the derivation is
  Kalmár's for that row of the truth table (`kalmarD`).
* **`prove f`**: `tautD` over all the variables of `f`, from no assumptions.
  **`prove_proves`**: for every tautology `f` built from `→` and `¬`, `prove f` is a checked
  derivation of `f` from no assumptions.
* **`prover f`**: the derivation in the format of the original checker `checkDeriv`, if it checks
  and ends in `f`; otherwise `none`. **`prover_sound`**: whatever it returns is a derivation of
  `f` that `checkDeriv` accepts (so the ant can check it). **`prover_isSome_iff`**: for formulas
  built from `→` and `¬`, it returns a derivation exactly when `f` is provable: a decision
  procedure for provability that hands over a checkable proof whenever the answer is yes.

The derivations are long (the truth table has `2ⁿ` rows, and each discharged assumption
multiplies the length by five); short proofs are the business of `tools/proof_search.py`.

Standard axioms only.
-/

namespace Ant

/-! ## The variables of a formula, as a list -/

/-- The variables of a formula, each once. -/
def Form.varsL : Form → List ℕ
  | .var n => [n]
  | .neg f => f.varsL
  | .and f g => (f.varsL ++ g.varsL).dedup
  | .or f g => (f.varsL ++ g.varsL).dedup
  | .imp f g => (f.varsL ++ g.varsL).dedup

theorem Form.mem_varsL {n : ℕ} : ∀ {f : Form}, n ∈ f.varsL ↔ n ∈ f.vars
  | .var m => by simp [Form.varsL, Form.vars]
  | .neg f => by simp [Form.varsL, Form.vars, Form.mem_varsL (f := f)]
  | .and f g => by
    simp [Form.varsL, Form.vars, List.mem_dedup, Form.mem_varsL (f := f), Form.mem_varsL (f := g)]
  | .or f g => by
    simp [Form.varsL, Form.vars, List.mem_dedup, Form.mem_varsL (f := f), Form.mem_varsL (f := g)]
  | .imp f g => by
    simp [Form.varsL, Form.vars, List.mem_dedup, Form.mem_varsL (f := f), Form.mem_varsL (f := g)]

theorem Form.nodup_varsL : ∀ f : Form, f.varsL.Nodup
  | .var _ => List.nodup_singleton _
  | .neg f => Form.nodup_varsL f
  | .and _ _ => List.nodup_dedup _
  | .or _ _ => List.nodup_dedup _
  | .imp _ _ => List.nodup_dedup _

/-! ## Eliminating the variables -/

/-- **Split on the variables `rem`**: a derivation of `f` from the literals, under `x`, of the
variables chosen so far. -/
def tautD (f : Form) : List ℕ → (ℕ → Bool) → List (Form × HJust)
  | [], x => kalmarD x f
  | n :: rest, x =>
    mpD (deduce (.neg (.var n)) (tautD f rest (Function.update x n false)))
      (mpD (deduce (.var n) (tautD f rest (Function.update x n true)))
        (impCasesD (.var n) f) (.imp (.imp (.neg (.var n)) f) f)) f

theorem lit_update_self (x : ℕ → Bool) (n : ℕ) (b : Bool) :
    lit (Function.update x n b) n = if b then .var n else .neg (.var n) := by
  cases b <;> simp [lit, Form.signed, Form.eval]

/-- **The splitting is correct**: for a tautology `f`, if the variables chosen so far and those
still to split cover `f`'s variables, the derivation checks from the literals chosen so far. -/
theorem tautD_proves {f : Form} (hf : f.ImpNeg) (ht : ∀ x, f.eval x = true) :
    ∀ (rem chosen : List ℕ) (x : ℕ → Bool), rem.Nodup → (∀ n ∈ rem, n ∉ chosen) →
    (∀ n ∈ f.vars, n ∈ chosen ∨ n ∈ rem) →
    Proves (chosen.map (lit x)) (tautD f rem x) f
  | [], chosen, x, _, _, hv => by
    have := kalmarD_proves x (chosen.map (lit x)) f hf (fun n hn => by
      rcases hv n hn with h | h
      · exact List.mem_map_of_mem h
      · cases h)
    simpa [tautD, Form.signed, ht x] using this
  | n :: rest, chosen, x, hnd, hdis, hv => by
    obtain ⟨hn_rest, hnd'⟩ := List.nodup_cons.1 hnd
    have hn_ch : n ∉ chosen := hdis n List.mem_cons_self
    have key : ∀ b : Bool, Proves (lit (Function.update x n b) n :: chosen.map (lit x))
        (tautD f rest (Function.update x n b)) f := by
      intro b
      have ih := tautD_proves hf ht rest (n :: chosen) (Function.update x n b) hnd'
        (by
          intro m hm hm'
          rcases List.mem_cons.1 hm' with rfl | hm'
          · exact hn_rest (by simpa using hm)
          · exact hdis m (List.mem_cons_of_mem _ hm) hm')
        (by
          intro m hm
          rcases hv m hm with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · rcases List.mem_cons.1 h with rfl | h
            · exact Or.inl List.mem_cons_self
            · exact Or.inr h)
      have hmap : chosen.map (lit (Function.update x n b)) = chosen.map (lit x) := by
        refine List.map_congr_left fun m hm => ?_
        have hmn : m ≠ n := fun e => hn_ch (e ▸ hm)
        have he : (Form.var m).eval (Function.update x n b) = (Form.var m).eval x := by
          simp [Form.eval, Function.update_of_ne hmn]
        simp only [lit, Form.signed, he]
      rw [List.map_cons, hmap] at ih
      exact ih
    have h1 := key true
    have h0 := key false
    rw [lit_update_self] at h1 h0
    simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h0
    rw [tautD]
    exact h0.deduce.mp (h1.deduce.mp (impCasesD_proves _ (.var n) f))

/-! ## The prover -/

/-- **The proof of a tautology**: split on all its variables, from no assumptions. -/
def prove (f : Form) : List (Form × HJust) := tautD f f.varsL fun _ => false

/-- **Every tautology built from `→` and `¬` gets a checked derivation.** -/
theorem prove_proves {f : Form} (hf : f.ImpNeg) (ht : ∀ x, f.eval x = true) :
    Proves [] (prove f) f :=
  tautD_proves hf ht f.varsL [] _ (Form.nodup_varsL f) (by simp)
    (fun n hn => Or.inr (Form.mem_varsL.2 hn))

/-- A derivation from no assumptions, in the format of `checkDeriv`. -/
def plainD (d : List (Form × HJust)) : List (Form × Just) := d.map fun l => (l.1, l.2.toJust)

/-- **The prover**: a derivation of `f` that the original checker accepts, or `none`. -/
def prover (f : Form) : Option (List (Form × Just)) :=
  if checkDeriv [] (plainD (prove f)) = true ∧
      ((plainD (prove f)).map Prod.fst).getLast? = some f then
    some (plainD (prove f))
  else none

/-- **Whatever the prover returns is a derivation of `f` accepted by `checkDeriv`.** -/
theorem prover_sound {f : Form} {d : List (Form × Just)} (h : prover f = some d) :
    checkDeriv [] d = true ∧ (d.map Prod.fst).getLast? = some f := by
  unfold prover at h
  split at h
  · rename_i hc
    cases h
    exact hc
  · cases h

/-- What the prover returns is a proof. -/
theorem provable_of_prover {f : Form} {d : List (Form × Just)} (h : prover f = some d) :
    Provable f := by
  obtain ⟨hc, hl⟩ := prover_sound h
  exact checkDeriv_sound [] d (by simp) hc f (List.mem_of_getLast? hl)

/-- **The prover finds every tautology built from `→` and `¬`.** -/
theorem prover_complete {f : Form} (hf : f.ImpNeg) (ht : ∀ x, f.eval x = true) :
    (prover f).isSome = true := by
  have h : checkDeriv [] (plainD (prove f)) = true ∧
      ((plainD (prove f)).map Prod.fst).getLast? = some f := (prove_proves hf ht).toCheckDeriv
  simp only [prover, h.1, h.2, and_self, ite_true, Option.isSome_some]

/-- **A decision procedure with certificates**: for formulas built from `→` and `¬`, the prover
returns a derivation exactly when the formula is provable. -/
theorem prover_isSome_iff {f : Form} (hf : f.ImpNeg) : (prover f).isSome = true ↔ Provable f := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h
    exact provable_of_prover hd
  · intro h
    exact prover_complete hf (soundness h)

/-! ## Example -/

/-- `¬¬A → A`, proved by the prover and checked by the original checker. -/
theorem prover_dnElim : ∃ d, prover (.imp (.neg (.neg fA)) fA) = some d ∧
    checkDeriv [] d = true := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1
    (prover_complete (f := .imp (.neg (.neg fA)) fA) (by simp [Form.ImpNeg, fA])
      (fun x => by cases h : x 0 <;> simp [Form.eval, fA, h]))
  exact ⟨d, hd, (prover_sound hd).1⟩

end Ant
