import Lpl.ProverShort
import Lpl.ClassicalLaws

/-!
# Goal-directed proofs

The truth-table method (`proveS`, `Lpl/ProverShort.lean`) walks through every row of the truth
table, even when a few steps would do: `(A → B) → ((B → C) → (A → C))` only needs `A`, `A → B`
and `B → C`, and two steps of modus ponens. **`proveG`** works the way a person would, from the
goal backwards, from a list of assumptions:

1. the goal is an assumption: use it;
2. the goal is `A → B`: assume `A`, prove `B`, and discharge `A` with the economical
   deduction program (`deduceS`);
3. the goal is the end of an assumption `X₁ → … → Xₘ → G`: prove the `Xᵢ`, and modus ponens;
4. the goal is an instance of a lemma whose shortest derivation is stored
   (`Lpl/ProofSearch.lean`, `Lpl/LemmaProofs.lean`, `Lpl/ClassicalLaws.lean`): that derivation,
   instantiated; or the goal is the conclusion of such a lemma: instantiate it, taking formulas
   the goal does not fix from the assumptions, and prove its premises (a lemma whose conclusion
   is a bare variable only when a premise is not fixed by the goal); a premise the goal does not
   fix is matched against an assumption, or filled in with subformulas of the assumptions and
   the goal and proved as an **intermediate goal** (so Peirce's law can serve as a step);
5. otherwise, if the assumptions imply the goal by truth tables, the truth-table method on
   `γ₁ → … → γₖ → G`, and modus ponens with the assumptions (not in the search for an
   intermediate goal, which stays syntactic and fast).

**`proverG`** tries both methods and returns the shortest proof that the original checker
`checkDeriv` accepts, or `prover`'s. As for `proverS`, the search is not proved correct; the
check makes that unnecessary. **`proverG_sound`**, **`proverG_isSome_iff`**: whatever it returns
is a derivation of `f` that `checkDeriv` accepts, and it returns one exactly when `f` is
provable.

Standard axioms only.
-/

namespace Ant

/-! ## Tools: truth tables, matching, the lemma library -/

/-- All assignments to the variables `vs` (the others false). -/
def assigns : List ℕ → List (ℕ → Bool)
  | [] => [fun _ => false]
  | n :: vs => (assigns vs).flatMap fun x => [Function.update x n false, Function.update x n true]

/-- Is `g` a tautology? (By its truth table.) -/
def isTaut (g : Form) : Bool := (assigns g.varsL).all fun x => g.eval x

/-- **Matching** a pattern against a formula: the pattern's variables are placeholders; `σ`
records what they stand for so far. -/
def matchF : Form → Form → List (ℕ × Form) → Option (List (ℕ × Form))
  | .var n, t, σ =>
    match σ.lookup n with
    | some u => if u = t then some σ else none
    | none => some ((n, t) :: σ)
  | .neg p, .neg t, σ => matchF p t σ
  | .imp p q, .imp t u, σ => (matchF p t σ).bind (matchF q u)
  | .and p q, .and t u, σ => (matchF p t σ).bind (matchF q u)
  | .or p q, .or t u, σ => (matchF p t σ).bind (matchF q u)
  | _, _, _ => none

/-- The substitution recorded by a match, for the variables `A`, `B`, `C`. -/
def matchSub (σ : List (ℕ × Form)) : ℕ → Form :=
  sub3 ((σ.lookup 0).getD fA) ((σ.lookup 1).getD fB) ((σ.lookup 2).getD fC)

/-- Are all the variables of `p` fixed by `σ`? -/
def bound (σ : List (ℕ × Form)) (p : Form) : Bool := p.varsL.all fun n => (σ.lookup n).isSome

/-- The ways to read `X₁ → … → Xₘ → G` as premises and a conclusion, with `m ≥ 1`. -/
def premSplits : Form → List (List Form × Form)
  | .imp x rest => ([x], rest) :: (premSplits rest).map fun (ps, c) => (x :: ps, c)
  | _ => []

/-- The stored shortest derivations of lemmas, over the variables `A`, `B`, `C`. -/
def lemmaLib : List (List (Form × Just)) :=
  [contraposeOpt, syllogismOpt, dnElimOpt, dnIntroOpt, negImpAnyOpt, impNegImpOpt, impCasesOpt,
    peirceOpt, claviusOpt]

/-- The order the search tries the lemmas in: those whose conclusions fix their placeholders
first, then those with a bare conclusion (Peirce's law and the law of Clavius before proof by
cases and `¬A → (A → B)`, whose premises can be anything). -/
def searchLib : List (List (Form × Just)) :=
  [contraposeOpt, syllogismOpt, dnIntroOpt, impNegImpOpt, peirceOpt, claviusOpt, dnElimOpt,
    impCasesOpt, negImpAnyOpt]

/-- The conclusion of a derivation: its last line. -/
def lastF (d : List (Form × Just)) : Form := ((d.map Prod.fst).getLast?).getD fA

/-- A chain of modus ponens: from a derivation of `X₁ → … → Xₘ → G` and derivations of the
`Xᵢ`, a derivation of `G`. -/
def mpChain : List (Form × HJust) → Form → List (List (Form × HJust)) → List (Form × HJust)
  | d, _, [] => d
  | d, .imp _ rest, p :: ps => mpChain (mpD p d rest) rest ps
  | d, _, _ :: _ => d

/-- The assumptions and goal as one formula: `γ₁ → … → γₖ → G`. -/
def hypChain (Γ : List Form) (g : Form) : Form := Γ.foldr Form.imp g

/-! ## The goal-directed search -/

/-- The subformulas of a formula, itself included. -/
def Form.subs : Form → List Form
  | .var n => [.var n]
  | .neg f => .neg f :: f.subs
  | .and f g => .and f g :: (f.subs ++ g.subs)
  | .or f g => .or f g :: (f.subs ++ g.subs)
  | .imp f g => .imp f g :: (f.subs ++ g.subs)

/-- The placeholders of `p` that `σ` does not fix yet. -/
def unboundVars (σ : List (ℕ × Form)) (p : Form) : List ℕ :=
  p.varsL.filter fun n => (σ.lookup n).isNone

/-- All ways to fix the placeholders `ns` with formulas from `pool`. -/
def fillings (pool : List Form) : List ℕ → List (List (ℕ × Form))
  | [] => [[]]
  | n :: ns => (fillings pool ns).flatMap fun a => pool.map fun t => (n, t) :: a

/-- Fix the placeholders of the premises in order: a premise whose placeholders are fixed is
proved; one with free placeholders is matched against an assumption, or else its placeholders
are filled with formulas from `pool` and the result proved, an **intermediate goal** (every
filling is tried, and the one with the shortest derivations kept). -/
def provePrems (prove : Form → Option (List (Form × HJust)))
    (fillProve : Option (Form → Option (List (Form × HJust)))) (Γ pool : List Form) :
    List Form → List (ℕ × Form) → Option (List (ℕ × Form) × List (List (Form × HJust)))
  | [], σ => some (σ, [])
  | x :: xs, σ =>
    if bound σ x then
      match prove (x.subst (matchSub σ)) with
      | none => none
      | some d => (provePrems prove fillProve Γ pool xs σ).map fun (σ', ds) => (σ', d :: ds)
    else
      (Γ.findSome? fun h =>
        match matchF x h σ with
        | none => none
        | some σ' =>
          (provePrems prove fillProve Γ pool xs σ').map fun (σ'', ds) =>
            (σ'', [(h, .hyp)] :: ds)) <|>
      match fillProve with
      | none => none
      | some pf =>
        -- every filling that works, and the one with the shortest derivations
        let results := (fillings pool (unboundVars σ x)).filterMap fun a =>
          let σ' := a ++ σ
          match pf (x.subst (matchSub σ')) with
          | none => none
          | some d => (provePrems prove fillProve Γ pool xs σ').map fun (σ'', ds) => (σ'', d :: ds)
        let size := fun (r : List (ℕ × Form) × List (List (Form × HJust))) =>
          (r.2.map List.length).sum
        results.foldl (fun best r => match best with
          | none => some r
          | some b => if size r < size b then some r else best) none

/-- **The goal-directed search**, with `fuel` bounding the depth: a derivation of `g` from the
assumptions `Γ`, or `none`. With `fill`, free placeholders of lemma premises may be filled in
(intermediate goals), at the first goal that is not an implication; the searches below it do not
fill in placeholders (otherwise the search grows far too fast). -/
def proveG : ℕ → Bool → List Form → Form → Option (List (Form × HJust))
  | 0, _, _, _ => none
  | fuel + 1, fill, Γ, g =>
    if g ∈ Γ then some [(g, .hyp)] else
    -- the goal is an instance of a stored lemma: use its shortest derivation
    let whole := lemmaLib.findSome? fun dL =>
      match matchF (lastF dL) g [] with
      | some σ => if bound σ (lastF dL) then some (toHD (substDeriv (matchSub σ) dL)) else none
      | none => none
    whole <|>
    match g with
    | .imp a b => (proveG fuel fill (a :: Γ) b).map (deduceS a)
    | _ =>
      -- formulas to fill free placeholders with: the subformulas of the assumptions and goal
      let pool := ((g :: Γ).flatMap Form.subs).dedup
      -- (each tried only if the ones before fail: in a chain of `<|>`, unlike `let`, the later
      -- alternatives are not computed when an earlier one succeeds)
      -- 3. from an assumption `X₁ → … → G`
      (Γ.findSome? fun h =>
        (premSplits h).findSome? fun (ps, c) =>
          if c = g then
            (ps.mapM (proveG fuel false Γ)).map fun ds => mpChain [(h, .hyp)] h ds
          else none) <|>
      -- 4. from a stored lemma
      (searchLib.findSome? fun dL =>
        (premSplits (lastF dL)).findSome? fun (ps, c) =>
          -- a bare conclusion matches every goal: only with a premise anchored in an assumption
          if (match c with | .var _ => true | _ => false) &&
              ps.all (bound ((matchF c g []).getD [])) then none else
            match matchF c g [] with
            | none => none
            | some σ =>
              (provePrems (proveG fuel false Γ) (if fill then some (proveG fuel false Γ) else none)
                  Γ pool ps σ).map fun (σ', ds) =>
                let s := matchSub σ'
                mpChain (toHD (substDeriv s dL)) ((lastF dL).subst s) ds) <|>
      -- 5. by truth tables, with the assumptions (not in the search for an intermediate goal)
      (if fill && isTaut (hypChain Γ g) then
        some (mpChain (proveS (hypChain Γ g)) (hypChain Γ g) (Γ.map fun h => [(h, .hyp)]))
      else none)

/-! ## The prover -/

/-- Does `d` pass the original checker, and end in `f`? -/
def okFor (f : Form) (d : List (Form × Just)) : Bool :=
  checkDeriv [] d && decide ((d.map Prod.fst).getLast? = some f)

/-- The candidates: goal-directed, and by truth tables; shortest first. -/
def candidates (f : Form) : List (List (Form × Just)) :=
  let cs := ((proveG 8 true [] f).map (fun d => [plainD (compact d)])).getD [] ++
    [plainD (proveS f)]
  cs.mergeSort fun a b => decide (a.length ≤ b.length)

/-- **The goal-directed prover**: the shortest candidate that `checkDeriv` accepts, otherwise
`prover`'s proof. -/
def proverG (f : Form) : Option (List (Form × Just)) :=
  match (candidates f).find? (okFor f) with
  | some d => some d
  | none => prover f

/-- **Whatever `proverG` returns is a derivation of `f` accepted by `checkDeriv`.** -/
theorem proverG_sound {f : Form} {d : List (Form × Just)} (h : proverG f = some d) :
    checkDeriv [] d = true ∧ (d.map Prod.fst).getLast? = some f := by
  unfold proverG at h
  split at h
  · rename_i d' hd'
    cases h
    have := List.find?_some hd'
    simpa [okFor] using this
  · exact prover_sound h

/-- **For formulas built from `→` and `¬`, `proverG` returns a derivation exactly when the
formula is provable.** -/
theorem proverG_isSome_iff {f : Form} (hf : f.ImpNeg) :
    (proverG f).isSome = true ↔ Provable f := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨hc, hl⟩ := proverG_sound hd
    exact checkDeriv_sound [] d (by simp) hc f (List.mem_of_getLast? hl)
  · intro h
    unfold proverG
    split
    · rfl
    · exact (prover_isSome_iff hf).2 h

end Ant
