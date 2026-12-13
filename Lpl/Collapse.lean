import Lpl.ProofTypeCount

/-!
# Collapsing a checker's logic

A test whose two branches do the same thing cannot affect the verdict. On the ant's path it is
a switch cell where turning or not makes no difference to the answer. `collapse` removes every
such test, bottom-up.

* `eval_collapse`: collapsing preserves the verdict on every input.
* `reduced_collapse`, `collapse_idem`: the result has no redundant tests, and collapsing again
  changes nothing. `leafCount_collapse_le`: it never has more leaves (proof types) than before.
* **`collapse_canonical`**: for a fixed reading order (variables tested in increasing order on
  every branch, `Ordered`), two checkers that agree on every input collapse to **the same
  tree**. So after collapsing, the tree, and its number of leaves, belongs to the logic, not to
  how the checker was built.
* **`resTree_collapsed`**, **`resolution_canonical`**: the compact resolution checker is already
  collapsed, and every checker for the same function that reads the bits in order 0, 1, …, 20
  collapses to it. Its 78 leaves are the canonical count for that reading order.
* **`order_matters`**: the reading order does change the collapsed tree. For the multiplexer
  "if `a` then `b` else `c`", reading `a` first gives 4 leaves, reading `c` first gives 6.

Standard axioms only.
-/

namespace Ant

deriving instance DecidableEq for BTree

/-! ## The collapse -/

/-- **Collapse**: remove every test whose two branches collapse to the same tree. -/
def BTree.collapse : BTree → BTree
  | .leaf b => .leaf b
  | .br v lo hi => if lo.collapse = hi.collapse then lo.collapse else .br v lo.collapse hi.collapse

/-- **Collapsing preserves the verdict.** -/
theorem eval_collapse (x : ℕ → Bool) : ∀ t : BTree, t.collapse.eval x = t.eval x
  | .leaf _ => rfl
  | .br v lo hi => by
    have h1 := eval_collapse x lo
    have h2 := eval_collapse x hi
    simp only [BTree.collapse]
    split_ifs with h
    · simp only [BTree.eval]
      cases hxv : x v
      · simp [h1]
      · simp only [ite_true]; rw [h, h2]
    · simp only [BTree.eval, h1, h2]

/-- No redundant tests. -/
def BTree.Reduced : BTree → Prop
  | .leaf _ => True
  | .br _ lo hi => lo ≠ hi ∧ lo.Reduced ∧ hi.Reduced

theorem reduced_collapse : ∀ t : BTree, t.collapse.Reduced
  | .leaf _ => trivial
  | .br v lo hi => by
    simp only [BTree.collapse]
    split_ifs with h
    · exact reduced_collapse lo
    · exact ⟨h, reduced_collapse lo, reduced_collapse hi⟩

theorem collapse_of_reduced : ∀ t : BTree, t.Reduced → t.collapse = t
  | .leaf _, _ => rfl
  | .br v lo hi, ⟨hne, hl, hh⟩ => by
    simp only [BTree.collapse, collapse_of_reduced lo hl, collapse_of_reduced hi hh, hne,
      ite_false]

/-- **Collapsing twice changes nothing.** -/
theorem collapse_idem (t : BTree) : t.collapse.collapse = t.collapse :=
  collapse_of_reduced _ (reduced_collapse t)

/-- **Collapsing never adds leaves.** -/
theorem leafCount_collapse_le : ∀ t : BTree, t.collapse.leafPaths.length ≤ t.leafPaths.length
  | .leaf _ => le_rfl
  | .br v lo hi => by
    have h1 := leafCount_collapse_le lo
    have h2 := leafCount_collapse_le hi
    simp only [BTree.collapse]
    split_ifs
    · simp only [BTree.leafPaths, List.length_append, List.length_map]; omega
    · simp only [BTree.leafPaths, List.length_append, List.length_map]; omega

/-! ## Reading order -/

/-- Every test is at least `k`, and tests increase along every branch. -/
def BTree.Ordered : ℕ → BTree → Prop
  | _, .leaf _ => True
  | k, .br v lo hi => k ≤ v ∧ lo.Ordered (v + 1) ∧ hi.Ordered (v + 1)

theorem ordered_mono : ∀ (t : BTree) {k k' : ℕ}, k' ≤ k → t.Ordered k → t.Ordered k'
  | .leaf _, _, _, _, _ => trivial
  | .br _ _ _, _, _, h, ⟨hv, hl, hh⟩ => ⟨le_trans h hv, hl, hh⟩

theorem ordered_collapse : ∀ (t : BTree) (k : ℕ), t.Ordered k → t.collapse.Ordered k
  | .leaf _, _, _ => trivial
  | .br v lo hi, k, ⟨hv, hl, hh⟩ => by
    simp only [BTree.collapse]
    split_ifs
    · exact ordered_mono _ (by omega) (ordered_collapse lo _ hl)
    · exact ⟨hv, ordered_collapse lo _ hl, ordered_collapse hi _ hh⟩

/-- An ordered tree does not read variables below `k`. -/
theorem ordered_eval_eq : ∀ (t : BTree) (k : ℕ), t.Ordered k → ∀ x y : ℕ → Bool,
    (∀ i, k ≤ i → x i = y i) → t.eval x = t.eval y
  | .leaf _, _, _, _, _, _ => rfl
  | .br v lo hi, k, ⟨hv, hl, hh⟩, x, y, hxy => by
    simp only [BTree.eval, hxy v hv]
    rw [ordered_eval_eq lo _ hl x y (fun i hi => hxy i (by omega)),
      ordered_eval_eq hi _ hh x y (fun i hi => hxy i (by omega))]

def BTree.nodes : BTree → ℕ
  | .leaf _ => 0
  | .br _ lo hi => lo.nodes + hi.nodes + 1

/-- Setting variable `v` does not affect a tree ordered above `v`. -/
theorem eval_update_above {t : BTree} {v : ℕ} (h : t.Ordered (v + 1)) (x : ℕ → Bool) (b : Bool) :
    t.eval (Function.update x v b) = t.eval x :=
  ordered_eval_eq t _ h _ _ (fun i hi => by rw [Function.update_of_ne (by omega)])

/-- **Canonicity**: reduced trees with the same reading order and the same verdicts are equal. -/
theorem canonical : ∀ (t s : BTree) (k : ℕ), t.Reduced → s.Reduced → t.Ordered k →
    s.Ordered k → (∀ x, t.eval x = s.eval x) → t = s
  | .leaf b, .leaf b', _, _, _, _, _, h => by
    have := h (fun _ => false); simp only [BTree.eval] at this; rw [this]
  | .leaf b, .br w a c, _, _, ⟨hne, ha, hc⟩, _, ⟨_, hoa, hoc⟩, h => by
    exfalso
    have e1 : BTree.leaf b = a := canonical _ _ (w + 1) trivial ha trivial hoa fun x => by
      have := h (Function.update x w false)
      simp only [BTree.eval, Function.update_self, Bool.false_eq_true, ite_false] at this
      rw [this, eval_update_above hoa]; rfl
    have e2 : BTree.leaf b = c := canonical _ _ (w + 1) trivial hc trivial hoc fun x => by
      have := h (Function.update x w true)
      simp only [BTree.eval, Function.update_self, ite_true] at this
      rw [this, eval_update_above hoc]; rfl
    exact hne (e1.symm.trans e2)
  | .br v a c, .leaf b, _, ⟨hne, ha, hc⟩, _, ⟨_, hoa, hoc⟩, _, h => by
    exfalso
    have e1 : a = BTree.leaf b := canonical _ _ (v + 1) ha trivial hoa trivial fun x => by
      have := h (Function.update x v false)
      simp only [BTree.eval, Function.update_self, Bool.false_eq_true, ite_false] at this
      rw [← this, eval_update_above hoa]; rfl
    have e2 : c = BTree.leaf b := canonical _ _ (v + 1) hc trivial hoc trivial fun x => by
      have := h (Function.update x v true)
      simp only [BTree.eval, Function.update_self, ite_true] at this
      rw [← this, eval_update_above hoc]; rfl
    exact hne (e1.trans e2.symm)
  | .br v a c, .br w a' c', k, ⟨hne, ha, hc⟩, ⟨hne', ha', hc'⟩, ⟨hkv, hoa, hoc⟩,
      ⟨hkw, hoa', hoc'⟩, h => by
    rcases lt_trichotomy v w with hvw | rfl | hvw
    · -- `v < w`: the right tree does not read `v`, so both branches of the left equal it
      exfalso
      have hs : (BTree.br w a' c').Ordered (v + 1) := ⟨by omega, hoa', hoc'⟩
      have e1 : a = .br w a' c' := canonical _ _ (v + 1) ha ⟨hne', ha', hc'⟩ hoa hs fun x => by
        have := h (Function.update x v false)
        simp only [BTree.eval, Function.update_self, Bool.false_eq_true, ite_false] at this
        rw [← eval_update_above hoa x false, this]
        exact eval_update_above hs x false
      have e2 : c = .br w a' c' := canonical _ _ (v + 1) hc ⟨hne', ha', hc'⟩ hoc hs fun x => by
        have := h (Function.update x v true)
        simp only [BTree.eval, Function.update_self, ite_true] at this
        rw [← eval_update_above hoc x true, this]
        exact eval_update_above hs x true
      exact hne (e1.trans e2.symm)
    · -- same first test: compare the branches
      have e1 : a = a' := canonical _ _ (v + 1) ha ha' hoa hoa' fun x => by
        have := h (Function.update x v false)
        simp only [BTree.eval, Function.update_self, Bool.false_eq_true, ite_false] at this
        rw [← eval_update_above hoa x false, this, eval_update_above hoa']
      have e2 : c = c' := canonical _ _ (v + 1) hc hc' hoc hoc' fun x => by
        have := h (Function.update x v true)
        simp only [BTree.eval, Function.update_self, ite_true] at this
        rw [← eval_update_above hoc x true, this, eval_update_above hoc']
      rw [e1, e2]
    · -- `w < v`: symmetric
      exfalso
      have hs : (BTree.br v a c).Ordered (w + 1) := ⟨by omega, hoa, hoc⟩
      have e1 : BTree.br v a c = a' := canonical _ _ (w + 1) ⟨hne, ha, hc⟩ ha' hs hoa' fun x => by
        rw [← eval_update_above hs x false, h]
        simp only [BTree.eval, Function.update_self, Bool.false_eq_true, ite_false]
        exact eval_update_above hoa' x false
      have e2 : BTree.br v a c = c' := canonical _ _ (w + 1) ⟨hne, ha, hc⟩ hc' hs hoc' fun x => by
        rw [← eval_update_above hs x true, h]
        simp only [BTree.eval, Function.update_self, ite_true]
        exact eval_update_above hoc' x true
      exact hne' (e1.symm.trans e2)
termination_by t s => t.nodes + s.nodes
decreasing_by all_goals simp only [BTree.nodes]; omega

/-- **Collapsing is canonical**: two checkers with the same reading order and the same verdict
on every input collapse to the same tree. -/
theorem collapse_canonical (t s : BTree) (k : ℕ) (ht : t.Ordered k) (hs : s.Ordered k)
    (h : ∀ x, t.eval x = s.eval x) : t.collapse = s.collapse :=
  canonical _ _ k (reduced_collapse t) (reduced_collapse s) (ordered_collapse t k ht)
    (ordered_collapse s k hs) (fun x => by rw [eval_collapse, eval_collapse, h])

/-! ## The resolution checker -/

theorem trie_ordered : ∀ (m k : ℕ) (S : List (List Bool)), (BTree.trie k m S).Ordered k
  | 0, _, _ => trivial
  | m + 1, k, S => by
    unfold BTree.trie
    split_ifs
    · trivial
    · exact ⟨le_rfl, trie_ordered m _ _, trie_ordered m _ _⟩

/-- **The resolution checker is already collapsed.** -/
theorem resTree_collapsed : Res.resTree.collapse = Res.resTree := by decide +kernel

/-- **Every checker for the same function, reading the bits in order, collapses to the
resolution checker**, so it has at least the resolution checker's 78 leaves. -/
theorem resolution_canonical (t : BTree) (ht : t.Ordered 0)
    (h : ∀ x, t.eval x = Res.resTree.eval x) :
    t.collapse = Res.resTree ∧ 78 ≤ t.leafPaths.length := by
  have e : t.collapse = Res.resTree := by
    rw [collapse_canonical t Res.resTree 0 ht (trie_ordered 21 0 _) h, resTree_collapsed]
  refine ⟨e, ?_⟩
  have := leafCount_collapse_le t
  rw [e] at this
  have h78 : Res.resTree.leafPaths.length = 78 := resLeaves_length
  omega

/-! ## The reading order matters -/

/-- Inputs for three variables `a, b, c` (variables 0, 1, 2). -/
def in3 (a b c : Bool) : ℕ → Bool := fun i => if i = 0 then a else if i = 1 then b else c

/-- The multiplexer "if `a` then `b` else `c`", reading `a` first. -/
def muxA : BTree := .br 0 (.br 2 (.leaf false) (.leaf true)) (.br 1 (.leaf false) (.leaf true))

/-- The same function, reading `c` first, then `b`, then `a`. -/
def muxC : BTree :=
  .br 2 (.br 1 (.leaf false) (.br 0 (.leaf false) (.leaf true)))
    (.br 1 (.br 0 (.leaf true) (.leaf false)) (.leaf true))

/-- **The reading order matters**: both trees compute the multiplexer and are already
collapsed, but one has 4 leaves and the other 6. -/
theorem order_matters :
    (∀ a b c : Bool, muxA.eval (in3 a b c) = muxC.eval (in3 a b c)) ∧
      muxA.collapse = muxA ∧ muxC.collapse = muxC ∧
      muxA.leafPaths.length = 4 ∧ muxC.leafPaths.length = 6 := by
  decide

end Ant
