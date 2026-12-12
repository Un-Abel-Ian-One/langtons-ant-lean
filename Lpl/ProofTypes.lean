import Lpl.ProofIdentity

/-!
# Proof types: the route the ant takes

Every compiled layout sends the ant along a staircase. The **route** of an input is that
staircase: the distances between the ant's turns and the switch cells it turns at
(`DTree.path`, which the correctness proof shows the ant follows). Inputs with the same route
are treated the same way by the checker at the large scale, so the route is a natural
**proof type**.

* `eval_eq_route`: the verdict is the parity of the number of turns on the route.
* **`route_determines_verdict`**: for **every** compiled layout, inputs with the same route
  get the same verdict. The verdict factors through the route (`verdict_factors`).

This gives a hierarchy of ways to tell proofs apart, from finest to coarsest:

> identity (`proof_identity_injective`: every proof distinct) → route (proof type) → verdict.

For the compact resolution checker both steps are strict, shown by examples checked by the
kernel (`route_coarser_than_identity`, `verdict_coarser_than_route`): two different proofs that
go wrong at the same place share a route, and two proofs that go wrong at different places have
different routes but the same verdict.

Standard axioms only.
-/

namespace Ant

/-- **The route** of input `x` through the layout compiled from `t` (constant bit `c`): the
distances between turns, and the switch cells the ant turns at. -/
def route (t : BTree) (c : ℕ) (x : ℕ → Bool) : List ℕ × List Pos :=
  (compileL t false c true 0 0 1 1).1.path x true 0 0

/-- The verdict is the parity of the number of turns on the route. -/
theorem eval_eq_route (t : BTree) (c : ℕ) (x : ℕ → Bool) (hc : x c = true) :
    t.eval x = decide ((route t c x).1.length % 2 = 1) := by
  rw [← compileL_parity x c hc t false true 0 0 1 1, Bool.false_xor]; rfl

/-- **The route determines the verdict**, for every compiled layout. -/
theorem route_determines_verdict (t : BTree) (c : ℕ) (x y : ℕ → Bool) (hx : x c = true)
    (hy : y c = true) (h : route t c x = route t c y) : t.eval x = t.eval y := by
  rw [eval_eq_route t c x hx, eval_eq_route t c y hy, h]

/-- The verdict factors through the route. -/
theorem verdict_factors (t : BTree) (c : ℕ) :
    ∃ f : List ℕ × List Pos → Bool, ∀ x, x c = true → t.eval x = f (route t c x) :=
  ⟨fun r => decide (r.1.length % 2 = 1), fun x hx => eval_eq_route t c x hx⟩

/-! ## The resolution checker -/

/-- The route (proof type) of a 21-bit resolution proof in the compact checker. -/
def proofType (bits : Fin 21 → Bool) : List ℕ × List Pos :=
  route Res.resTree 21 (encodeInput 21 bits)

/-- The tree's verdict on a proof is determined by its proof type. -/
theorem proofType_determines_verdict (b b' : Fin 21 → Bool) (h : proofType b = proofType b') :
    Res.resTree.eval (encodeInput 21 b) = Res.resTree.eval (encodeInput 21 b') :=
  route_determines_verdict _ _ _ _ (by simp [encodeInput]) (by simp [encodeInput]) h

/-- A 21-bit proof from a string of `0`s and `1`s. -/
def ofStr (s : String) : Fin 21 → Bool := fun i => (Res.ofString s).getD i false

/-- **Identity is finer than proof type.** Two different proofs that both go wrong at their
second bit (they start `11`, which no valid refutation does) have the same route. -/
theorem route_coarser_than_identity :
    ofStr "110000000000000000000" ≠ ofStr "111111111111111111111" ∧
      proofType (ofStr "110000000000000000000") = proofType (ofStr "111111111111111111111") := by
  decide +kernel

/-- **Proof type is finer than verdict.** Two rejected proofs that go wrong at different places
(after `11`, and after `101`) have different routes. -/
theorem verdict_coarser_than_route :
    proofType (ofStr "110000000000000000000") ≠ proofType (ofStr "101000000000000000000") ∧
      Res.resTree.eval (encodeInput 21 (ofStr "110000000000000000000")) = false ∧
      Res.resTree.eval (encodeInput 21 (ofStr "101000000000000000000")) = false := by
  decide +kernel

end Ant
