import Lpl.TurnCount
import Lpl.Collapse

/-!
# What axioms look like to the ant

Propositional formulas are compiled into checkers **following their syntax**, with short-circuit
evaluation: read the formula left to right and stop as soon as the answer is known.

* `Form.toTree`, **`checker_eval`**: the compiled checker computes the formula.
* **`tautology_iff_memCollapse`**: a formula is a tautology exactly when its checker collapses to
  the single leaf "true". `memCollapse` is collapse with memory: along each branch it remembers
  the answers already read, so a variable read twice (as in `A → (B → A)`) is resolved. So
  semantically **every axiom looks the same**: the trivial checker that always says yes.
* What tells axioms apart is **how** they are true. Each assignment sends the ant along a route;
  the routes record which facts the formula consulted. **`axiom_profiles`** computes, for five
  standard axioms and modus ponens, the number of distinct routes and how many turns each takes
  (by the turn-count formula: true facts consulted, plus a correction). The profiles are all
  different (`profiles_distinct`), though all six formulas are tautologies
  (`axioms_are_tautologies`).

| formula | routes | turns (number of routes) |
|---|---|---|
| K: `A → (B → A)` | 3 | 1 (2), 3 (1) |
| S: `(A → (B → C)) → ((A → B) → (A → C))` | 4 | 1 (1), 3 (2), 7 (1) |
| DN: `¬¬A → A` | 2 | 1 (1), 3 (1) |
| EM: `A ∨ ¬A` | 2 | 1 (2) |
| CP: `(¬B → ¬A) → (A → B)` | 4 | 1 (3), 3 (1) |
| MP: `(A ∧ (A → B)) → B` | 3 | 1 (1), 3 (1), 5 (1) |

The profile is a fingerprint of the formula **as written**, with its evaluation order. A
logically equivalent formula can have a different profile.

Standard axioms only.
-/

namespace Ant

/-! ## Formulas and the syntax-following compiler -/

/-- Propositional formulas over variables `0, 1, 2, …`. -/
inductive Form
  | var (n : ℕ)
  | neg (f : Form)
  | and (f g : Form)
  | or (f g : Form)
  | imp (f g : Form)

def Form.eval (x : ℕ → Bool) : Form → Bool
  | .var n => x n
  | .neg f => !f.eval x
  | .and f g => f.eval x && g.eval x
  | .or f g => f.eval x || g.eval x
  | .imp f g => !f.eval x || g.eval x

/-- **Short-circuit compilation**: a tree that evaluates `f` and then continues with `t` if it
is true and with `e` if it is false. -/
def Form.toTree : Form → BTree → BTree → BTree
  | .var n, t, e => .br n e t
  | .neg f, t, e => f.toTree e t
  | .and f g, t, e => f.toTree (g.toTree t e) e
  | .or f g, t, e => f.toTree t (g.toTree t e)
  | .imp f g, t, e => f.toTree (g.toTree t e) t

theorem eval_toTree (x : ℕ → Bool) : ∀ (f : Form) (t e : BTree),
    (f.toTree t e).eval x = if f.eval x then t.eval x else e.eval x
  | .var n, t, e => by
    simp only [Form.toTree, BTree.eval, Form.eval]; by_cases h : x n = true <;> simp [h]
  | .neg f, t, e => by
    rw [Form.toTree, eval_toTree x f]; cases hf : f.eval x <;> simp [Form.eval, hf]
  | .and f g, t, e => by
    rw [Form.toTree, eval_toTree x f, eval_toTree x g]
    cases hf : f.eval x <;> cases hg : g.eval x <;> simp [Form.eval, hf, hg]
  | .or f g, t, e => by
    rw [Form.toTree, eval_toTree x f, eval_toTree x g]
    cases hf : f.eval x <;> cases hg : g.eval x <;> simp [Form.eval, hf, hg]
  | .imp f g, t, e => by
    rw [Form.toTree, eval_toTree x f, eval_toTree x g]
    cases hf : f.eval x <;> cases hg : g.eval x <;> simp [Form.eval, hf, hg]

/-- The checker of a formula. -/
def Form.checker (f : Form) : BTree := f.toTree (.leaf true) (.leaf false)

/-- **The checker computes the formula.** -/
theorem checker_eval (f : Form) (x : ℕ → Bool) : f.checker.eval x = f.eval x := by
  rw [Form.checker, eval_toTree]; cases f.eval x <;> rfl

/-! ## Collapse with memory: every tautology collapses to "true" -/

/-- Collapse, remembering the answers already read on the way down. -/
def BTree.memCollapse (known : ℕ → Option Bool) : BTree → BTree
  | .leaf b => .leaf b
  | .br v lo hi =>
    match known v with
    | some false => lo.memCollapse known
    | some true => hi.memCollapse known
    | none =>
      if lo.memCollapse (Function.update known v (some false)) =
          hi.memCollapse (Function.update known v (some true))
      then lo.memCollapse (Function.update known v (some false))
      else .br v (lo.memCollapse (Function.update known v (some false)))
        (hi.memCollapse (Function.update known v (some true)))

/-- An input agrees with what is known. -/
def Agrees (known : ℕ → Option Bool) (x : ℕ → Bool) : Prop := ∀ v b, known v = some b → x v = b

theorem agrees_update {known : ℕ → Option Bool} {x : ℕ → Bool} (h : Agrees known x) (v : ℕ) :
    Agrees (Function.update known v (some (x v))) x := fun w b hw => by
  by_cases hvw : w = v
  · subst hvw; simpa using hw
  · rw [Function.update_of_ne hvw] at hw; exact h w b hw

/-- Collapse with memory preserves the verdict on agreeing inputs. -/
theorem eval_memCollapse : ∀ (t : BTree) (known : ℕ → Option Bool) (x : ℕ → Bool),
    Agrees known x → (t.memCollapse known).eval x = t.eval x
  | .leaf _, _, _, _ => rfl
  | .br v lo hi, known, x, hx => by
    simp only [BTree.memCollapse, BTree.eval]
    cases hk : known v with
    | some b =>
      have hxv := hx v b hk
      cases b <;> simp only [hxv] <;> simp [eval_memCollapse _ known x hx]
    | none =>
      simp only
      cases hxv : x v
      · have hlo : (lo.memCollapse (Function.update known v (some false))).eval x = lo.eval x := by
          have := eval_memCollapse lo _ x (agrees_update hx v); rwa [hxv] at this
        by_cases heq : lo.memCollapse (Function.update known v (some false)) =
            hi.memCollapse (Function.update known v (some true))
        · simp only [iff_true_intro heq, ite_true]; rw [hlo]; simp
        · simp only [iff_false_intro heq, ite_false, BTree.eval, hxv]; simpa using hlo
      · have hhi : (hi.memCollapse (Function.update known v (some true))).eval x = hi.eval x := by
          have := eval_memCollapse hi _ x (agrees_update hx v); rwa [hxv] at this
        by_cases heq : lo.memCollapse (Function.update known v (some false)) =
            hi.memCollapse (Function.update known v (some true))
        · simp only [iff_true_intro heq, ite_true]; rw [heq, hhi]
        · simp only [iff_false_intro heq, ite_false, BTree.eval, hxv]; simpa using hhi

/-- An input agreeing with what is known always exists. -/
theorem exists_agrees (known : ℕ → Option Bool) : ∃ x, Agrees known x :=
  ⟨fun v => (known v).getD false, fun v b h => by simp [h]⟩

theorem agrees_of_update {known : ℕ → Option Bool} {x : ℕ → Bool} {v : ℕ} {b : Bool}
    (hk : known v = none) (h : Agrees (Function.update known v (some b)) x) :
    Agrees known x ∧ x v = b := by
  refine ⟨fun w c hw => ?_, h v b (by simp)⟩
  by_cases hvw : w = v
  · subst hvw; rw [hk] at hw; exact absurd hw (by simp)
  · exact h w c (by rw [Function.update_of_ne hvw]; exact hw)

/-- If a tree says "true" on every input agreeing with what is known, it collapses to "true". -/
theorem memCollapse_true : ∀ (t : BTree) (known : ℕ → Option Bool),
    (∀ x, Agrees known x → t.eval x = true) → t.memCollapse known = .leaf true
  | .leaf b, known, h => by
    obtain ⟨x, hx⟩ := exists_agrees known
    have := h x hx; simp only [BTree.eval] at this; rw [this]; rfl
  | .br v lo hi, known, h => by
    simp only [BTree.memCollapse]
    cases hk : known v with
    | some b =>
      cases b
      · exact memCollapse_true lo known fun x hx => by
          have := h x hx; simp only [BTree.eval, hx v false hk] at this; simpa using this
      · exact memCollapse_true hi known fun x hx => by
          have := h x hx; simp only [BTree.eval, hx v true hk, ite_true] at this; exact this
    | none =>
      simp only
      have hlo := memCollapse_true lo (Function.update known v (some false)) fun x hx => by
        obtain ⟨hx', hxv⟩ := agrees_of_update hk hx
        have := h x hx'; simp only [BTree.eval, hxv] at this; simpa using this
      have hhi := memCollapse_true hi (Function.update known v (some true)) fun x hx => by
        obtain ⟨hx', hxv⟩ := agrees_of_update hk hx
        have := h x hx'; simp only [BTree.eval, hxv, ite_true] at this; exact this
      rw [hlo, hhi]; simp

/-- **A formula is a tautology exactly when its checker collapses to "true".** So every axiom,
read semantically, is the same trivial checker. -/
theorem tautology_iff_memCollapse (f : Form) :
    (∀ x, f.eval x = true) ↔ f.checker.memCollapse (fun _ => none) = .leaf true := by
  constructor
  · intro h
    exact memCollapse_true _ _ fun x _ => by rw [checker_eval]; exact h x
  · intro h x
    have := eval_memCollapse f.checker (fun _ => none) x (fun _ _ h => by simp at h)
    rw [h, checker_eval] at this
    exact this.symm

/-! ## Axiom fingerprints -/

/-- Assignments to `A, B, C` (variables 0, 1, 2); variable 3 is the checker's constant bit. -/
def asg (a b c : Bool) : ℕ → Bool :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else true

def allAsg : List (ℕ → Bool) :=
  [asg false false false, asg false false true, asg false true false, asg false true true,
    asg true false false, asg true false true, asg true true false, asg true true true]

/-- The turn counts of a formula's distinct routes (one entry per route). -/
def routeTurns (f : Form) : List ℕ :=
  ((allAsg.map fun x => (f.checker.decisions x, (route f.checker 3 x).1.length)).dedup).map
    Prod.snd

def fA : Form := .var 0
def fB : Form := .var 1
def fC : Form := .var 2

/-- K: `A → (B → A)`. -/
def axK : Form := .imp fA (.imp fB fA)
/-- S: `(A → (B → C)) → ((A → B) → (A → C))`. -/
def axS : Form := .imp (.imp fA (.imp fB fC)) (.imp (.imp fA fB) (.imp fA fC))
/-- DN: `¬¬A → A`. -/
def axDN : Form := .imp (.neg (.neg fA)) fA
/-- EM: `A ∨ ¬A`. -/
def axEM : Form := .or fA (.neg fA)
/-- CP: `(¬B → ¬A) → (A → B)`. -/
def axCP : Form := .imp (.imp (.neg fB) (.neg fA)) (.imp fA fB)
/-- MP, as a formula: `(A ∧ (A → B)) → B`. -/
def axMP : Form := .imp (.and fA (.imp fA fB)) fB

/-- All six are tautologies (over `A, B, C`). -/
theorem axioms_are_tautologies : ∀ f ∈ [axK, axS, axDN, axEM, axCP, axMP],
    ∀ x ∈ allAsg, f.eval x = true := by
  decide +kernel

/-- **The six fingerprints**: the turn counts of each formula's distinct routes. -/
theorem axiom_profiles :
    [axK, axS, axDN, axEM, axCP, axMP].map routeTurns =
      [[1, 1, 3], [1, 3, 3, 7], [1, 3], [1, 1], [1, 1, 1, 3], [1, 3, 5]] := by
  decide +kernel

/-- **The fingerprints are all different**, though all six formulas are tautologies. -/
theorem profiles_distinct : ([axK, axS, axDN, axEM, axCP, axMP].map routeTurns).Nodup := by
  rw [axiom_profiles]; decide

end Ant
