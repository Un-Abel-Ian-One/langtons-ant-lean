import Lpl.FOL
import Mathlib.Data.List.Sublists

/-!
# Monadic first-order logic is decidable

A formula is **monadic** when every atom has exactly one argument (`Formula.monadic`): only unary
relations. Validity of monadic formulas is decidable, by Löwenheim's finite model property.

* **Types.** In a structure, the *type* of an element is the list of which of `φ`'s relation
  symbols it satisfies, a list of `k` bits. Elements of the same type cannot be told apart by `φ`.
* **Transfer** (`transfer`). If a map `τ` from a structure onto a list `L` keeps the relation
  symbols of `φ`, then `φ` holds in the structure exactly when it holds in `L` (`evalF`, with `∀`
  ranging over `L`), under assignments that `τ` matches on `φ`'s free variables.
* **The procedure** (`decideM`): for every nonempty set `L` of bit lists of length `k` (a sublist
  of all `2^k` of them) and every assignment of the free variables in `L`, evaluate `φ`.
  **`decideM_iff`**: for monadic `φ`, `decideM φ = true` exactly when `φ` is valid.
* **`small_countermodel`**: a monadic formula that is not valid fails in a structure of at most
  `2^k` elements.
* **`provable_decideM`**: so every provable monadic formula passes `decideM`; when it fails, the
  formula is not provable. (The converse, valid ⇒ provable, is the completeness theorem.)
* Examples, by `decide`: `∀x P x → ∃x P x` and `∀x (P x → Q x) → (∀x P x → ∀x Q x)` pass;
  `∃x P x → ∀x P x` fails, so it is not provable.

Standard axioms only.
-/

namespace Ant
namespace FOL

/-! ## The fragment -/

/-- Every atom has exactly one argument. -/
def Formula.monadic : Formula → Bool
  | .atom _ xs => xs.length == 1
  | .neg φ => φ.monadic
  | .imp φ ψ => φ.monadic && ψ.monadic
  | .all φ => φ.monadic

/-- The relation symbols of a formula. -/
def Formula.preds : Formula → List ℕ
  | .atom r _ => [r]
  | .neg φ => φ.preds
  | .imp φ ψ => φ.preds ++ ψ.preds
  | .all φ => φ.preds

/-- A bound on the free variables: every free variable is below it. -/
def Formula.fb : Formula → ℕ
  | .atom _ xs => (xs.map (· + 1)).foldr max 0
  | .neg φ => φ.fb
  | .imp φ ψ => max φ.fb ψ.fb
  | .all φ => φ.fb - 1

theorem lt_fb_atom {r x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x < (Formula.atom r xs).fb := by
  simp only [Formula.fb]
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-! ## Truth in a finite list -/

/-- Truth of `φ` when `∀` ranges over the list `L`, relation symbol `r` holds of `d` when
`P r d`, and variable `i` is `e i`. -/
def evalF {D : Type} (L : List D) (P : ℕ → D → Bool) : (ℕ → D) → Formula → Bool
  | e, .atom r [x] => P r (e x)
  | _, .atom _ _ => false
  | e, .neg φ => !evalF L P e φ
  | e, .imp φ ψ => !evalF L P e φ || evalF L P e ψ
  | e, .all φ => L.all fun d => evalF L P (scons d e) φ

/-- **Transfer**: a map onto `L` that keeps the relation symbols keeps truth. -/
theorem transfer {D : Type} (M : Str) (τ : M.α → D) (L : List D) (P : ℕ → D → Bool)
    (ps : List ℕ) (hsurj : ∀ d ∈ L, ∃ a, τ a = d) (hin : ∀ a, τ a ∈ L)
    (hP : ∀ r ∈ ps, ∀ a, (P r (τ a) = true ↔ M.rel r [a])) :
    ∀ φ : Formula, φ.monadic = true → (∀ r ∈ φ.preds, r ∈ ps) →
      ∀ (v : ℕ → M.α) (e : ℕ → D), (∀ i < φ.fb, e i = τ (v i)) →
        (Realize M v φ ↔ evalF L P e φ = true) := by
  intro φ
  induction φ with
  | atom r xs =>
    intro hm hp v e he
    simp only [Formula.monadic, beq_iff_eq] at hm
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hm
    have hx := he x (lt_fb_atom (List.mem_singleton_self x))
    simp only [Realize, List.map_cons, List.map_nil, evalF, hx]
    exact (hP r (hp r (by simp [Formula.preds])) (v x)).symm
  | neg φ ih =>
    intro hm hp v e he
    simp only [Realize, evalF, Bool.not_eq_eq_eq_not, Bool.not_true]
    rw [ih hm hp v e he]
    simp
  | imp φ ψ ihφ ihψ =>
    intro hm hp v e he
    simp only [Formula.monadic, Bool.and_eq_true] at hm
    simp only [Formula.preds, List.mem_append] at hp
    simp only [Formula.fb] at he
    simp only [Realize, evalF, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    rw [ihφ hm.1 (fun r h => hp r (Or.inl h)) v e (fun i hi => he i (by omega)),
      ihψ hm.2 (fun r h => hp r (Or.inr h)) v e (fun i hi => he i (by omega))]
    cases evalF L P e φ <;> simp
  | all φ ih =>
    intro hm hp v e he
    simp only [Formula.fb] at he
    simp only [Realize, evalF, List.all_eq_true]
    constructor
    · intro h d hd
      obtain ⟨a, rfl⟩ := hsurj d hd
      refine (ih hm hp (scons a v) (scons (τ a) e) ?_).1 (h a)
      intro i hi
      cases i with
      | zero => rfl
      | succ j => exact he j (by omega)
    · intro h a
      refine (ih hm hp (scons a v) (scons (τ a) e) ?_).2 (h _ (hin a))
      intro i hi
      cases i with
      | zero => rfl
      | succ j => exact he j (by omega)

/-! ## The procedure -/

/-- All lists of `k` bits. -/
def allTypes : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allTypes k).flatMap fun t => [false :: t, true :: t]

theorem mem_allTypes : ∀ t : List Bool, t ∈ allTypes t.length
  | [] => by simp [allTypes]
  | b :: t => by
    simp only [List.length_cons, allTypes, List.mem_flatMap]
    exact ⟨t, mem_allTypes t, by cases b <;> simp⟩

theorem allTypes_length : ∀ k, (allTypes k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [allTypes, List.length_flatMap, List.length_cons, List.length_nil]
    simp [allTypes_length k, pow_succ]

/-- All lists of `n` elements of `L`. -/
def assigns {D : Type} (L : List D) : ℕ → List (List D)
  | 0 => [[]]
  | n + 1 => L.flatMap fun d => (assigns L n).map (d :: ·)

theorem mem_assigns {D : Type} (L : List D) :
    ∀ ev : List D, (∀ d ∈ ev, d ∈ L) → ev ∈ assigns L ev.length
  | [], _ => by simp [assigns]
  | d :: ev, h => by
    simp only [List.length_cons, assigns, List.mem_flatMap, List.mem_map]
    exact ⟨d, h d List.mem_cons_self, ev,
      mem_assigns L ev (fun d' hd' => h d' (List.mem_cons_of_mem _ hd')), rfl⟩

theorem of_mem_assigns {D : Type} (L : List D) :
    ∀ (n : ℕ) (ev : List D), ev ∈ assigns L n → ev.length = n ∧ ∀ d ∈ ev, d ∈ L
  | 0, ev, h => by simp only [assigns, List.mem_singleton] at h; subst h; simp
  | n + 1, ev, h => by
    simp only [assigns, List.mem_flatMap, List.mem_map] at h
    obtain ⟨d, hd, ev', hev', rfl⟩ := h
    obtain ⟨h1, h2⟩ := of_mem_assigns L n ev' hev'
    refine ⟨by simp [h1], fun d' hd' => ?_⟩
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact hd
    · exact h2 d' hd'

/-- Relation symbol `r` holds of the type `t`: its bit for `r`. -/
def typeP (ps : List ℕ) (r : ℕ) (t : List Bool) : Bool := t.getD (ps.idxOf r) false

/-- **The decision procedure**: `φ` holds for every nonempty set of types and every assignment
of the free variables. -/
def decideM (φ : Formula) : Bool :=
  let ps := φ.preds.dedup
  (allTypes ps.length).sublists.all fun L =>
    L.isEmpty || (assigns L φ.fb).all fun ev => evalF L (typeP ps) (fun i => ev.getD i []) φ

/-! ## Correctness -/

open Classical in
/-- The type of an element: which of the symbols `ps` it satisfies. -/
noncomputable def typeOf (M : Str) (ps : List ℕ) (a : M.α) : List Bool :=
  ps.map fun r => decide (M.rel r [a])

theorem typeP_typeOf (M : Str) {ps : List ℕ} (_hps : ps.Nodup) {r : ℕ} (hr : r ∈ ps) (a : M.α) :
    typeP ps r (typeOf M ps a) = true ↔ M.rel r [a] := by
  have hi : ps.idxOf r < ps.length := List.idxOf_lt_length_of_mem hr
  simp only [typeP, typeOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, List.getElem_idxOf,
    decide_eq_true_eq]

/-- The structure on a set of types `L`: its elements, with the relations the types say. -/
def strOf (ps : List ℕ) (L : List (List Bool)) : Str :=
  ⟨{ t // t ∈ L }, fun r xs => match xs with
    | [t] => typeP ps r t.1 = true
    | _ => False⟩

/-- **The procedure is sound**: what passes it is valid. -/
theorem valid_of_decideM {φ : Formula} (hm : φ.monadic = true) (h : decideM φ = true) :
    Valid φ := by
  classical
  intro M v
  set ps := φ.preds.dedup
  have hps : ps.Nodup := List.nodup_dedup _
  set L := (allTypes ps.length).filter fun t => decide (∃ a, typeOf M ps a = t)
  have hlen : ∀ a, (typeOf M ps a).length = ps.length := fun a => by simp [typeOf]
  have hin : ∀ a, typeOf M ps a ∈ L := fun a => by
    simp only [L, List.mem_filter, decide_eq_true_eq]
    exact ⟨hlen a ▸ mem_allTypes _, a, rfl⟩
  have hsurj : ∀ d ∈ L, ∃ a, typeOf M ps a = d := fun d hd => by
    simp only [L, List.mem_filter, decide_eq_true_eq] at hd
    exact hd.2
  have hL : L ∈ (allTypes ps.length).sublists := List.mem_sublists.2 (List.filter_sublist)
  set ev := (List.range φ.fb).map fun i => typeOf M ps (v i)
  have hev : ev ∈ assigns L φ.fb := by
    have := mem_assigns L ev (fun d hd => by
      simp only [ev, List.mem_map] at hd
      obtain ⟨i, -, rfl⟩ := hd
      exact hin _)
    simpa [ev] using this
  simp only [decideM, List.all_eq_true, Bool.or_eq_true] at h
  rcases h L hL with he | h
  · have := hin (v 0)
    simp only [List.isEmpty_iff] at he
    rw [he] at this
    simp at this
  · have := h ev hev
    refine (transfer M (typeOf M ps) L (typeP ps) ps hsurj hin
      (fun r hr a => typeP_typeOf M hps hr a) φ hm (fun r hr => List.mem_dedup.2 hr) v _
      ?_).2 this
    intro i hi
    simp [ev, List.getD_eq_getElem?_getD, hi]

/-- **The procedure is complete**: every valid monadic formula passes it. -/
theorem decideM_of_valid {φ : Formula} (hm : φ.monadic = true) (h : Valid φ) :
    decideM φ = true := by
  simp only [decideM, List.all_eq_true, Bool.or_eq_true]
  intro L _
  rcases L with _ | ⟨t0, L'⟩
  · left; rfl
  right
  intro ev hev
  set L := t0 :: L'
  set ps := φ.preds.dedup
  obtain ⟨hl, hevL⟩ := of_mem_assigns L _ ev hev
  let v : ℕ → (strOf ps L).α := fun i =>
    if hi : ev.getD i [] ∈ L then ⟨_, hi⟩ else ⟨t0, List.mem_cons_self⟩
  refine (transfer (strOf ps L) Subtype.val L (typeP ps) ps (fun d hd => ⟨⟨d, hd⟩, rfl⟩)
    (fun a => a.2) (fun r _ a => Iff.rfl) φ hm (fun r hr => List.mem_dedup.2 hr) v _ ?_).1
    (h (strOf ps L) v)
  intro i hi
  have hm' : ev.getD i [] ∈ L := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hevL _ (List.getElem_mem _)
  change ev.getD i [] = (v i).1
  rw [show v i = ⟨_, hm'⟩ from dite_eq_left hm']

/-- **Monadic validity is decidable**: for monadic `φ`, the procedure says `true` exactly when
`φ` is valid. -/
theorem decideM_iff {φ : Formula} (hm : φ.monadic = true) : decideM φ = true ↔ Valid φ :=
  ⟨valid_of_decideM hm, decideM_of_valid hm⟩

/-- **The finite model property**: a monadic formula that is not valid fails in a structure with
at most `2^k` elements, `k` the number of its relation symbols. -/
theorem small_countermodel {φ : Formula} (hm : φ.monadic = true) (h : ¬ Valid φ) :
    ∃ L : List (List Bool), L.length ≤ 2 ^ φ.preds.dedup.length ∧
      ∃ v : ℕ → (strOf φ.preds.dedup L).α, ¬ Realize (strOf φ.preds.dedup L) v φ := by
  have hd : decideM φ = false := by
    by_contra hc
    exact h (valid_of_decideM hm (by simpa using hc))
  simp only [decideM, List.all_eq_false] at hd
  obtain ⟨L, hL, hf⟩ := hd
  simp only [Bool.or_eq_true, not_or, List.all_eq_true, not_forall] at hf
  obtain ⟨hne, ev, hev, hf⟩ := hf
  have hlen : L.length ≤ 2 ^ φ.preds.dedup.length := by
    rw [← allTypes_length]; exact (List.mem_sublists.1 hL).length_le
  rcases L with _ | ⟨t0, L'⟩
  · simp at hne
  refine ⟨_, hlen, ?_⟩
  obtain ⟨hl, hevL⟩ := of_mem_assigns _ _ ev hev
  let v : ℕ → (strOf φ.preds.dedup (t0 :: L')).α := fun i =>
    if hi : ev.getD i [] ∈ t0 :: L' then ⟨_, hi⟩ else ⟨t0, List.mem_cons_self⟩
  refine ⟨v, fun hr => ?_⟩
  have := (transfer (strOf φ.preds.dedup (t0 :: L')) Subtype.val (t0 :: L') (typeP _) _
    (fun d hd => ⟨⟨d, hd⟩, rfl⟩) (fun a => a.2) (fun r _ a => Iff.rfl) φ hm
    (fun r hr => List.mem_dedup.2 hr) v (fun i => ev.getD i []) ?_).1 hr
  · exact hf this
  intro i hi
  have hm' : ev.getD i [] ∈ t0 :: L' := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hevL _ (List.getElem_mem _)
  change ev.getD i [] = (v i).1
  rw [show v i = ⟨_, hm'⟩ from dite_eq_left hm']

/-- **Every provable monadic formula passes the procedure.** -/
theorem provable_decideM {φ : Formula} (hm : φ.monadic = true) (h : Provable φ) :
    decideM φ = true :=
  decideM_of_valid hm (soundness h)

/-- **What fails the procedure is not provable.** -/
theorem not_provable_of_decideM {φ : Formula} (hm : φ.monadic = true) (h : decideM φ = false) :
    ¬ Provable φ := fun hp => by simp [provable_decideM hm hp] at h

/-! ## Examples -/

/-- `Q x`, a second unary relation symbol. -/
def Q (x : ℕ) : Formula := .atom 2 [x]

/-- `∃x P x`, written `¬∀x ¬P x`. -/
def exP : Formula := .neg (.all (.neg (P 0)))

/-- `∀x P x → ∃x P x`: valid (structures are nonempty). -/
theorem allEx_valid : Valid (.imp (.all (P 0)) exP) :=
  valid_of_decideM rfl (by decide)

/-- `∀x (P x → Q x) → (∀x P x → ∀x Q x)`: valid. -/
theorem allImp_valid :
    Valid (.imp (.all (.imp (P 0) (Q 0))) (.imp (.all (P 0)) (.all (Q 0)))) :=
  valid_of_decideM rfl (by decide)

/-- `∃x P x → ∀x P x`: not valid, so not provable. -/
theorem exAll_not_provable : ¬ Provable (.imp exP (.all (P 0))) :=
  not_provable_of_decideM rfl (by decide)

end FOL
end Ant
