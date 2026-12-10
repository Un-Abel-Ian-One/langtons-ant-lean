import Lpl.SpacingProof2

/-!
# Every Boolean function of `n` bits is computed by the ant

* `BTree.ofFun`: the truth-table decision tree of a function of the first `n` input bits.
* `BTree.eval_ofFun`: it evaluates to the function.
* `encodeInput`: `n` input bits written as variables `0, …, n-1`, plus the constant bit
  (variable `n`, always `true`) that the compiler uses for forced turns.
* **`every_function`**: for every `n`, every `f : (Fin n → Bool) → Bool` and every input
  `b`, the ant on the compiled layout, with `b` written into the grid, ends on a highway
  heading south-east **if and only if** `f b = true`.
-/

namespace Ant

/-- The truth-table tree: test variables `k, k+1, …, k+m-1` in turn; at a leaf, evaluate `f`
on the assignment built so far (starting from `a`). -/
def BTree.ofFunAux (f : (ℕ → Bool) → Bool) : ℕ → ℕ → (ℕ → Bool) → BTree
  | _, 0, a => .leaf (f a)
  | k, m + 1, a =>
    .br k (BTree.ofFunAux f (k + 1) m (Function.update a k false))
      (BTree.ofFunAux f (k + 1) m (Function.update a k true))

/-- The truth-table tree of `f`, testing the first `n` variables. -/
def BTree.ofFun (n : ℕ) (f : (ℕ → Bool) → Bool) : BTree := BTree.ofFunAux f 0 n (fun _ => false)

/-- The truth-table tree evaluates `f` on the input's tested variables, and on the starting
assignment elsewhere. -/
theorem BTree.eval_ofFunAux (f : (ℕ → Bool) → Bool) (x : ℕ → Bool) :
    ∀ (m k : ℕ) (a : ℕ → Bool),
      (BTree.ofFunAux f k m a).eval x = f (fun i => if k ≤ i ∧ i < k + m then x i else a i)
  | 0, k, a => by
    simp only [BTree.ofFunAux, BTree.eval]
    congr 1; funext i; split_ifs with h
    · omega
    · rfl
  | m + 1, k, a => by
    simp only [BTree.ofFunAux, BTree.eval]
    rw [BTree.eval_ofFunAux f x m (k + 1), BTree.eval_ofFunAux f x m (k + 1)]
    have key : ∀ bb : Bool, x k = bb →
        (fun i => if k + 1 ≤ i ∧ i < k + 1 + m then x i else Function.update a k bb i) =
          (fun i => if k ≤ i ∧ i < k + (m + 1) then x i else a i) := by
      intro bb hbb
      funext i
      by_cases hik : i = k
      · subst hik; simp [hbb]
      · rw [Function.update_of_ne hik]
        have hiff : (k + 1 ≤ i ∧ i < k + 1 + m) ↔ (k ≤ i ∧ i < k + (m + 1)) := by omega
        simp only [hiff]
    by_cases hx : x k = true
    · simp only [hx, ite_true]; rw [key true hx]
    · simp only [hx, Bool.false_eq_true, ite_false]; rw [key false (by simpa using hx)]

theorem BTree.eval_ofFun (n : ℕ) (f : (ℕ → Bool) → Bool) (x : ℕ → Bool) :
    (BTree.ofFun n f).eval x = f (fun i => if i < n then x i else false) := by
  rw [BTree.ofFun, BTree.eval_ofFunAux]
  congr 1; funext i
  have hiff : (0 ≤ i ∧ i < 0 + n) ↔ i < n := by omega
  simp only [hiff]

/-! ## Every function of `n` bits -/

/-- `n` input bits as variables `0, …, n-1`; every other variable, in particular the
constant bit `n`, is `true`. -/
def encodeInput (n : ℕ) (b : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then b ⟨i, h⟩ else true

/-- The tree used for a function of `n` bits. -/
def treeOf (n : ℕ) (f : (Fin n → Bool) → Bool) : BTree :=
  BTree.ofFun n (fun x => f (fun i => x i))

/-- The ant layout for a function of `n` bits. -/
def layoutOf (n : ℕ) (f : (Fin n → Bool) → Bool) : DTree :=
  (compileL (treeOf n f) false n true 0 0 1 1).1

theorem treeOf_eval (n : ℕ) (f : (Fin n → Bool) → Bool) (b : Fin n → Bool) :
    (treeOf n f).eval (encodeInput n b) = f b := by
  rw [treeOf, BTree.eval_ofFun]
  congr 1; funext i
  simp [encodeInput, i.isLt]

/-- **Every Boolean function of `n` bits is computed by the ant.** For every `n`, every
`f : (Fin n → Bool) → Bool` and every input `b`, the ant on the compiled layout, with `b`
written into the grid, ends on a highway heading south-east if and only if `f b = true`. -/
theorem every_function (n : ℕ) (f : (Fin n → Bool) → Bool) (b : Fin n → Bool) :
    ∃ T, IsHighway (seed.addBlack ((layoutOf n f).black (encodeInput n b))) T 104 ∧
      ((run (T + 104) (seed.addBlack ((layoutOf n f).black (encodeInput n b)))).pos -
        (run T (seed.addBlack ((layoutOf n f).black (encodeInput n b)))).pos = shiftSE ↔
          f b = true) := by
  have h := ant_computes (treeOf n f) n (encodeInput n b) (by simp [encodeInput])
  rwa [treeOf_eval] at h

end Ant
