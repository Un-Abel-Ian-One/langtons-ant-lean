import Lpl.Hilbert

/-!
# First-order logic: a Hilbert system and its derivation checker

A first-order language with relation symbols `0, 1, 2, …` of any arity, no function symbols and
no equality. Variables are **de Bruijn indices**: in `∀ φ`, index `0` of `φ` is the bound variable
and index `n + 1` is the variable `n` outside. So no variable is ever captured, and the side
conditions of the usual quantifier axioms ("`t` is free for `x`", "`x` is not free in `φ`") become
plain renamings.

* `Formula`: atoms `R x₁ … xₖ`, `¬`, `→`, `∀`. `Formula.rename`: rename the free variables.
* `Str`, `Realize`, `Valid`: a structure is a type with a relation for each symbol; a formula is
  valid when it holds in every structure under every assignment of the variables.
* **`Provable`**: Mendelson's system, in de Bruijn form. The propositional schemas K, S, CP of
  `Lpl/Hilbert.lean` with first-order formulas substituted (`propAx`); **∀-elimination**
  `∀ φ → φ[y]` (`allE`); **∀ over →** `∀ (φ↑ → ψ) → (φ → ∀ ψ)`, where `φ↑` is `φ` with its
  variables shifted so that it does not mention the bound one (`allD`); **modus ponens**; and
  **generalization**, from `φ` infer `∀ φ`.
* **`soundness`**: every provable formula is valid.
* `checkDeriv`: a Boolean derivation checker, as in `Lpl/Hilbert.lean`, with two new kinds of
  justification. **`checkDeriv_sound`**: every line of a checked derivation is provable.
  **`provable_iff_deriv`**: a formula is provable exactly when it is the last line of some checked
  derivation.
* Examples, checked by the kernel: `∀x P x → ∀x P x` (`allId_checks`) and the quantifier swap
  `∀x ∀y R x y → ∀y ∀x R x y` (`swap_checks`); and `P x → ∀x P x` is not provable
  (`not_provable_upgrade`).

Standard axioms only.
-/

namespace Ant
namespace FOL

/-! ## Syntax -/

/-- First-order formulas, with de Bruijn variables. -/
inductive Formula
  | atom (r : ℕ) (xs : List ℕ)
  | neg (φ : Formula)
  | imp (φ ψ : Formula)
  | all (φ : Formula)
  deriving DecidableEq, Repr

/-- A renaming, moved under a binder: the bound variable stays, the others are renamed. -/
def up (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Rename the free variables. -/
def Formula.rename : (ℕ → ℕ) → Formula → Formula
  | ρ, .atom r xs => .atom r (xs.map ρ)
  | ρ, .neg φ => .neg (φ.rename ρ)
  | ρ, .imp φ ψ => .imp (φ.rename ρ) (ψ.rename ρ)
  | ρ, .all φ => .all (φ.rename (up ρ))

/-- Shift every free variable up by one, so that the formula can go under a `∀` without mentioning
the bound variable. -/
def Formula.lift (φ : Formula) : Formula := φ.rename Nat.succ

/-- The renaming that instantiates the bound variable of a `∀ φ` with `y`: in `φ`, index `0`
becomes `y` and index `n + 1` becomes `n`. -/
def inst (y : ℕ) : ℕ → ℕ
  | 0 => y
  | n + 1 => n

/-! ## Semantics -/

/-- A structure: a domain, and a relation on it for each relation symbol. -/
structure Str where
  α : Type
  rel : ℕ → List α → Prop

/-- Put `a` in front of an assignment: it becomes the value of variable `0`. -/
def scons {α : Type} (a : α) (v : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => v n

/-- Truth of a formula in a structure, under an assignment of the variables. -/
def Realize (M : Str) : (ℕ → M.α) → Formula → Prop
  | v, .atom r xs => M.rel r (xs.map v)
  | v, .neg φ => ¬ Realize M v φ
  | v, .imp φ ψ => Realize M v φ → Realize M v ψ
  | v, .all φ => ∀ a, Realize M (scons a v) φ

/-- Valid: true in every structure, under every assignment. -/
def Valid (φ : Formula) : Prop := ∀ (M : Str) (v : ℕ → M.α), Realize M v φ

theorem scons_up {α : Type} (a : α) (v : ℕ → α) (ρ : ℕ → ℕ) :
    scons a v ∘ up ρ = scons a (v ∘ ρ) := by
  funext n; cases n <;> rfl

/-- **Renaming the variables = reading the assignment through the renaming.** -/
theorem realize_rename (M : Str) : ∀ (φ : Formula) (ρ : ℕ → ℕ) (v : ℕ → M.α),
    Realize M v (φ.rename ρ) ↔ Realize M (v ∘ ρ) φ
  | .atom r xs, ρ, v => by simp only [Formula.rename, Realize, List.map_map]
  | .neg φ, ρ, v => by simp only [Formula.rename, Realize, realize_rename M φ]
  | .imp φ ψ, ρ, v => by simp only [Formula.rename, Realize, realize_rename M φ, realize_rename M ψ]
  | .all φ, ρ, v => by
    simp only [Formula.rename, Realize, realize_rename M φ, scons_up]

/-! ## Propositional instances -/

/-- Substitute first-order formulas for the variables of a propositional formula (`∧` and `∨`
become their definitions by `¬` and `→`). -/
def ofForm (σ : ℕ → Formula) : Form → Formula
  | .var n => σ n
  | .neg f => .neg (ofForm σ f)
  | .and f g => .neg (.imp (ofForm σ f) (.neg (ofForm σ g)))
  | .or f g => .imp (.neg (ofForm σ f)) (ofForm σ g)
  | .imp f g => .imp (ofForm σ f) (ofForm σ g)

open Classical in
/-- A propositional instance is true when its skeleton is, with each variable valued by the truth
of what is substituted for it. -/
theorem realize_ofForm (M : Str) (v : ℕ → M.α) (σ : ℕ → Formula) : ∀ f : Form,
    Realize M v (ofForm σ f) ↔ f.eval (fun n => decide (Realize M v (σ n))) = true
  | .var n => by simp only [ofForm, Form.eval, decide_eq_true_eq]
  | .neg f => by
    simp only [ofForm, Realize, Form.eval, realize_ofForm M v σ f, Bool.not_eq_true',
      Bool.not_eq_true]
  | .and f g => by
    simp only [ofForm, Realize, Form.eval, realize_ofForm M v σ f, realize_ofForm M v σ g,
      Bool.and_eq_true]
    cases f.eval _ <;> cases g.eval _ <;> simp
  | .or f g => by
    simp only [ofForm, Realize, Form.eval, realize_ofForm M v σ f, realize_ofForm M v σ g,
      Bool.or_eq_true]
    cases f.eval _ <;> cases g.eval _ <;> simp
  | .imp f g => by
    simp only [ofForm, Realize, Form.eval, realize_ofForm M v σ f, realize_ofForm M v σ g,
      Bool.or_eq_true]
    cases f.eval _ <;> cases g.eval _ <;> simp

/-- Substitute `a, b, c` for `A, B, C`. -/
def sub3 (a b c : Formula) : ℕ → Formula := fun n => if n = 0 then a else if n = 1 then b else c

/-- An instance of the propositional schema K, S or CP. -/
def propAx (k : Fin 3) (a b c : Formula) : Formula := ofForm (sub3 a b c) (schema k)

/-- `∀`-elimination: `∀ φ → φ[y]`. -/
def allEAx (φ : Formula) (y : ℕ) : Formula := .imp (.all φ) (φ.rename (inst y))

/-- `∀` over `→`: `∀ (φ↑ → ψ) → (φ → ∀ ψ)`. -/
def allDAx (φ ψ : Formula) : Formula := .imp (.all (.imp φ.lift ψ)) (.imp φ (.all ψ))

/-! ## Provability and soundness -/

/-- **Provability** in the first-order Hilbert system. -/
inductive Provable : Formula → Prop
  | prop (k : Fin 3) (a b c : Formula) : Provable (propAx k a b c)
  | allE (φ : Formula) (y : ℕ) : Provable (allEAx φ y)
  | allD (φ ψ : Formula) : Provable (allDAx φ ψ)
  | mp {p q : Formula} : Provable p → Provable (.imp p q) → Provable q
  | gen {p : Formula} : Provable p → Provable (.all p)

theorem valid_propAx (k : Fin 3) (a b c : Formula) : Valid (propAx k a b c) := by
  intro M v
  rw [propAx, realize_ofForm]
  exact schema_taut k _

theorem valid_allEAx (φ : Formula) (y : ℕ) : Valid (allEAx φ y) := by
  intro M v h
  rw [realize_rename]
  have e : v ∘ inst y = scons (v y) v := by funext n; cases n <;> rfl
  rw [e]
  exact h (v y)

theorem valid_allDAx (φ ψ : Formula) : Valid (allDAx φ ψ) := by
  intro M v h hφ a
  apply h a
  rw [Formula.lift, realize_rename]
  exact hφ

/-- **Soundness**: every provable formula is valid. -/
theorem soundness {φ : Formula} (h : Provable φ) : Valid φ := by
  induction h with
  | prop k a b c => exact valid_propAx k a b c
  | allE φ y => exact valid_allEAx φ y
  | allD φ ψ => exact valid_allDAx φ ψ
  | mp _ _ ihp ihpq => exact fun M v => ihpq M v (ihp M v)
  | gen _ ih => exact fun M v a => ih M (scons a v)

/-! ## Derivations and their checker -/

/-- How a line is justified: an axiom instance (propositional, `∀`-elimination, `∀` over `→`),
modus ponens from lines `i` (`P`) and `j` (`P → Q`), or generalization of line `i`. -/
inductive Just
  | prop (k : Fin 3) (a b c : Formula)
  | allE (φ : Formula) (y : ℕ)
  | allD (φ ψ : Formula)
  | mp (i j : ℕ)
  | gen (i : ℕ)
  deriving DecidableEq, Repr

/-- Is line `f` justified, given the earlier lines? -/
def lineOK (prev : List Formula) (f : Formula) : Just → Bool
  | .prop k a b c => decide (f = propAx k a b c)
  | .allE φ y => decide (f = allEAx φ y)
  | .allD φ ψ => decide (f = allDAx φ ψ)
  | .mp i j =>
    match prev[i]?, prev[j]? with
    | some p, some pq => decide (pq = .imp p f)
    | _, _ => false
  | .gen i =>
    match prev[i]? with
    | some p => decide (f = .all p)
    | none => false

/-- **The derivation checker**: every line is justified by axioms or by earlier lines. -/
def checkDeriv : List Formula → List (Formula × Just) → Bool
  | _, [] => true
  | prev, (f, j) :: rest => lineOK prev f j && checkDeriv (prev ++ [f]) rest

theorem lineOK_provable {prev : List Formula} {f : Formula} {j : Just}
    (hprev : ∀ p ∈ prev, Provable p) (h : lineOK prev f j = true) : Provable f := by
  cases j with
  | prop k a b c =>
    simp only [lineOK, decide_eq_true_eq] at h
    rw [h]; exact Provable.prop k a b c
  | allE φ y =>
    simp only [lineOK, decide_eq_true_eq] at h
    rw [h]; exact Provable.allE φ y
  | allD φ ψ =>
    simp only [lineOK, decide_eq_true_eq] at h
    rw [h]; exact Provable.allD φ ψ
  | mp i j =>
    simp only [lineOK] at h
    split at h
    · rename_i p pq hp hpq
      simp only [decide_eq_true_eq] at h
      subst h
      exact Provable.mp (hprev p (List.mem_of_getElem? hp)) (hprev _ (List.mem_of_getElem? hpq))
    · exact absurd h (by simp)
  | gen i =>
    simp only [lineOK] at h
    split at h
    · rename_i p hp
      simp only [decide_eq_true_eq] at h
      rw [h]; exact Provable.gen (hprev p (List.mem_of_getElem? hp))
    · exact absurd h (by simp)

/-- **Every line of a checked derivation is provable.** -/
theorem checkDeriv_sound : ∀ (prev : List Formula) (d : List (Formula × Just)),
    (∀ p ∈ prev, Provable p) → checkDeriv prev d = true → ∀ f ∈ d.map Prod.fst, Provable f
  | _, [], _, _ => by simp
  | prev, (f, j) :: rest, hprev, h => by
    simp only [checkDeriv, Bool.and_eq_true] at h
    obtain ⟨hline, hrest⟩ := h
    have hf : Provable f := lineOK_provable hprev hline
    intro g hg
    simp only [List.map_cons, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf
    · exact checkDeriv_sound (prev ++ [f]) rest (fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact hprev p hp
        · rw [List.mem_singleton] at hp; rw [hp]; exact hf) hrest g hg

/-! ## Every provable formula has a checked derivation -/

/-- Shift the line numbers a justification refers to. -/
def Just.shift (n : ℕ) : Just → Just
  | .mp i j => .mp (i + n) (j + n)
  | .gen i => .gen (i + n)
  | j => j

/-- Shift the line numbers of a whole derivation, to put it after `n` other lines. -/
def shiftD (n : ℕ) (d : List (Formula × Just)) : List (Formula × Just) :=
  d.map fun l => (l.1, l.2.shift n)

theorem checkDeriv_append : ∀ (prev : List Formula) (d e : List (Formula × Just)),
    checkDeriv prev (d ++ e) = (checkDeriv prev d && checkDeriv (prev ++ d.map Prod.fst) e)
  | prev, [], e => by simp [checkDeriv]
  | prev, (f, j) :: d, e => by
    simp only [List.cons_append, checkDeriv, checkDeriv_append (prev ++ [f]) d e, List.map_cons,
      List.append_assoc, List.nil_append, Bool.and_assoc]

theorem lineOK_shift (pre q : List Formula) (f : Formula) (j : Just) :
    lineOK (pre ++ q) f (j.shift pre.length) = lineOK q f j := by
  have key : ∀ i, (pre ++ q)[i + pre.length]? = q[i]? := fun i => by
    rw [List.getElem?_append_right (by omega)]
    congr 1; omega
  cases j <;> simp only [Just.shift, lineOK, key]

theorem checkDeriv_shift (pre : List Formula) : ∀ (q : List Formula) (d : List (Formula × Just)),
    checkDeriv (pre ++ q) (shiftD pre.length d) = checkDeriv q d
  | q, [] => rfl
  | q, (f, j) :: d => by
    simp only [shiftD, List.map_cons, checkDeriv] at *
    rw [lineOK_shift, List.append_assoc]
    exact congrArg _ (checkDeriv_shift pre (q ++ [f]) d)

theorem map_fst_shiftD (n : ℕ) (d : List (Formula × Just)) :
    (shiftD n d).map Prod.fst = d.map Prod.fst := by
  simp [shiftD, Function.comp_def]

/-- `d` derives `φ`: the checker accepts it and its last line is `φ`. -/
def Derives (d : List (Formula × Just)) (φ : Formula) : Prop :=
  checkDeriv [] d = true ∧ (d.map Prod.fst).getLast? = some φ

theorem getElem?_last {l : List Formula} {φ : Formula} (h : l.getLast? = some φ)
    (r : List Formula) :
    (l ++ r)[l.length - 1]? = some φ := by
  rw [List.getLast?_eq_getElem?] at h
  have hl : l.length - 1 < l.length := by
    rcases Nat.eq_zero_or_pos l.length with h0 | h0
    · rw [List.length_eq_zero_iff.1 h0] at h; simp at h
    · omega
  rw [List.getElem?_append_left hl]
  exact h

instance (d : List (Formula × Just)) (φ : Formula) : Decidable (Derives d φ) := by
  unfold Derives; infer_instance

/-- A single axiom line derives its formula. -/
theorem derives_single {φ : Formula} {j : Just} (h : lineOK [] φ j = true) : Derives [(φ, j)] φ :=
  ⟨by simp [checkDeriv, h], rfl⟩

/-- Derivations of `p` and `p → q` give one of `q`. -/
theorem Derives.mp {d e : List (Formula × Just)} {p q : Formula} (hd : Derives d p)
    (he : Derives e (.imp p q)) :
    Derives (d ++ shiftD d.length e ++ [(q, .mp (d.length - 1) (d.length + e.length - 1))]) q := by
  obtain ⟨hd1, hd2⟩ := hd
  obtain ⟨he1, he2⟩ := he
  have hen : e ≠ [] := by rintro rfl; simp at he2
  have hel : 0 < e.length := List.length_pos_of_ne_nil hen
  refine ⟨?_, by simp⟩
  have hs : checkDeriv (d.map Prod.fst) (shiftD d.length e) = true := by
    have := checkDeriv_shift (d.map Prod.fst) [] e
    simp only [List.append_nil, List.length_map] at this
    rw [this]; exact he1
  rw [List.append_assoc, checkDeriv_append, checkDeriv_append, hd1, List.nil_append, hs]
  simp only [map_fst_shiftD, Bool.true_and, checkDeriv, lineOK, Bool.and_true]
  have h1 : (d.map Prod.fst ++ e.map Prod.fst)[d.length - 1]? = some p := by
    have := getElem?_last hd2 (e.map Prod.fst)
    simpa using this
  have h2 : (d.map Prod.fst ++ e.map Prod.fst)[d.length + e.length - 1]? = some (.imp p q) := by
    have := getElem?_last he2 []
    rw [List.append_nil] at this
    rw [List.getElem?_append_right (by simp; omega)]
    simpa [show d.length + e.length - 1 - d.length = e.length - 1 by omega] using this
  rw [h1, h2]
  simp

/-- A derivation of `p` gives one of `∀ p`. -/
theorem Derives.gen {d : List (Formula × Just)} {p : Formula} (hd : Derives d p) :
    Derives (d ++ [(.all p, .gen (d.length - 1))]) (.all p) := by
  obtain ⟨hd1, hd2⟩ := hd
  refine ⟨?_, by simp⟩
  rw [checkDeriv_append, hd1]
  have h1 := getElem?_last hd2 []
  rw [List.append_nil] at h1
  simp only [List.nil_append, Bool.true_and, checkDeriv, lineOK, Bool.and_true]
  simp only [List.length_map] at h1
  rw [h1]
  simp

/-- **Every provable formula has a checked derivation.** -/
theorem exists_deriv {φ : Formula} (h : Provable φ) : ∃ d, Derives d φ := by
  induction h with
  | prop k a b c => exact ⟨_, derives_single (j := .prop k a b c) (by simp [lineOK])⟩
  | allE φ y => exact ⟨_, derives_single (j := .allE φ y) (by simp [lineOK])⟩
  | allD φ ψ => exact ⟨_, derives_single (j := .allD φ ψ) (by simp [lineOK])⟩
  | mp _ _ ihp ihpq =>
    obtain ⟨d, hd⟩ := ihp
    obtain ⟨e, he⟩ := ihpq
    exact ⟨_, hd.mp he⟩
  | gen _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨_, hd.gen⟩

/-- **Provable = the last line of a checked derivation.** -/
theorem provable_iff_deriv {φ : Formula} : Provable φ ↔ ∃ d, Derives d φ := by
  constructor
  · exact exists_deriv
  · rintro ⟨d, h1, h2⟩
    exact checkDeriv_sound [] d (by simp) h1 φ (List.mem_of_getLast? h2)

/-! ## Examples -/

/-- `P x`, for a unary relation symbol `P = 0`. -/
def P (x : ℕ) : Formula := .atom 0 [x]

/-- `R x y`, for a binary relation symbol `R = 1`. -/
def R (x y : ℕ) : Formula := .atom 1 [x, y]

/-- A derivation of `∀x P x → ∀x P x`: `∀x P x → P y`, generalize, distribute. -/
def allIdDeriv : List (Formula × Just) :=
  [ (allEAx (P 0) 0, .allE (P 0) 0),
    (.all (allEAx (P 0) 0), .gen 0),
    (allDAx (.all (P 0)) (P 0), .allD (.all (P 0)) (P 0)),
    (.imp (.all (P 0)) (.all (P 0)), .mp 1 2) ]

theorem allId_checks : Derives allIdDeriv (.imp (.all (P 0)) (.all (P 0))) := by decide

/-- `∀x ∀y R x y`; in de Bruijn form `∀ ∀ R 1 0`. -/
def swapL : Formula := .all (.all (R 1 0))

/-- `∀y ∀x R x y`; in de Bruijn form `∀ ∀ R 0 1`. -/
def swapR : Formula := .all (.all (R 0 1))

/-- A derivation of the quantifier swap `∀x ∀y R x y → ∀y ∀x R x y`. With `a = 0`, `b = 1` free:
`A → ∀y R a y` and `∀y R a y → R a b` (`∀`-elimination twice), chained by K and S into
`A → R a b`; then generalize and distribute over `a`, and again over `b` (`A` is closed, so
`A↑ = A`). -/
def swapDeriv : List (Formula × Just) :=
  let A := swapL
  let q := Formula.all (R 1 0)
  let r := R 0 1
  [ (.imp A q, .allE (.all (R 1 0)) 0),                                     -- 0
    (.imp q r, .allE (R 1 0) 1),                                            -- 1
    (propAx 0 (.imp q r) A A, .prop 0 (.imp q r) A A),                      -- 2: K
    (.imp A (.imp q r), .mp 1 2),                                           -- 3
    (propAx 1 A q r, .prop 1 A q r),                                        -- 4: S
    (.imp (.imp A q) (.imp A r), .mp 3 4),                                  -- 5
    (.imp A r, .mp 0 5),                                                    -- 6
    (.all (.imp A r), .gen 6),                                              -- 7
    (allDAx A r, .allD A r),                                                -- 8
    (.imp A (.all r), .mp 7 8),                                             -- 9
    (.all (.imp A (.all r)), .gen 9),                                       -- 10
    (allDAx A (.all r), .allD A (.all r)),                                  -- 11
    (.imp A swapR, .mp 10 11) ]                                             -- 12

theorem swap_checks : Derives swapDeriv (.imp swapL swapR) := by decide

/-- **The quantifier swap is valid**, by soundness. -/
theorem swap_valid : Valid (.imp swapL swapR) :=
  soundness (provable_iff_deriv.2 ⟨_, swap_checks⟩)

/-- **Not everything is provable**: `P x → ∀x P x` is not valid (a structure where `P` holds of one
element only), so it is not provable. -/
theorem not_provable_upgrade : ¬ Provable (.imp (P 0) (.all (P 0))) := by
  intro h
  have hv := soundness h ⟨Bool, fun _ l => l = [true]⟩ (fun _ => true)
  have := hv rfl false
  simp [Realize, P, scons] at this

end FOL
end Ant
