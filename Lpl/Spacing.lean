import Lpl.Trees

/-!
# From any Boolean function to an ant layout

* `BTree`: ordinary decision trees with Boolean leaves. Every Boolean function has one.
* `compileL`: compile a `BTree` into a parity tree of switches. Reading variable `v` turns when
  `x v = true`; at a leaf whose turn parity is wrong, a **forced turn** on the constant input
  bit `c` (always `true`, its cell always black) fixes it. Distances are chosen by a **tick
  layout**: each switch lands on the next multiple of a large gap in its direction of travel,
  so every switch cell has its own position, far from every other branch's road.
* `compileL_parity`: **logical correctness for every tree**. The ant's turn parity equals the
  tree's value on every input.
* `two_var_checker`: for **all 16 Boolean functions of two variables** and all inputs, the
  compiled layout passes the arithmetic test, so (by `DTree.correct`) the ant ends south-east
  exactly when the function is true.

* `three_var_checker`: the same for **all 256 Boolean functions of three variables**. The
  arithmetic test for all 2,048 cases is evaluated by `native_decide`.

Geometric correctness for trees of every size (that the tick layout always passes the test)
is not yet proved in general.
-/

set_option linter.style.native false

namespace Ant

/-- Ordinary decision trees with Boolean leaves. -/
inductive BTree
  | leaf (b : Bool)
  | br (v : ℕ) (lo hi : BTree)

def BTree.eval : BTree → (ℕ → Bool) → Bool
  | .leaf b, _ => b
  | .br v lo hi, x => if x v then hi.eval x else lo.eval x

/-- The gap between ticks. -/
def gap : ℤ := 1024

/-- The distance (in periods, at least 1) that takes a head at coordinate `cur` to `target`. -/
def tickD (cur target : ℤ) : ℕ := max 1 ((target - cur + 7) / 8).toNat

/-- The head's coordinate in its direction of travel. -/
def coordAlong (sw : Bool) (p : Pos) (acc : ℕ) : ℤ :=
  if sw then aC p + 8 * acc else bC p + 8 * acc

/-- **Compile a decision tree into a spaced parity tree.** State: turn parity `par`, constant
variable `c`, head facing `sw` whose last turn was at `p`, `acc` periods ago, and the next free
ticks `ta` (south-west legs) and `tb` (south-east legs). Returns the tree and updated ticks. -/
def compileL : BTree → Bool → ℕ → Bool → Pos → ℕ → ℕ → ℕ → DTree × ℕ × ℕ
  | .leaf b, par, c, sw, p, acc, ta, tb =>
    if b = par then (.leaf, ta, tb)
    else
      (.node c true (tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap)) .leaf .leaf,
        if sw then ta + 1 else ta, if sw then tb else tb + 1)
  | .br v lo hi, par, c, sw, p, acc, ta, tb =>
    let d := tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap)
    let rT := compileL hi (!par) c (!sw) (turnPos sw (adv sw p (acc + d))) 0
      (if sw then ta + 1 else ta) (if sw then tb else tb + 1)
    let rS := compileL lo par c sw p (acc + d) rT.2.1 rT.2.2
    (.node v true d rT.1 rS.1, rS.2.1, rS.2.2)

/-- **Logical correctness for every tree.** If the constant bit `c` is `true`, the parity of the
number of turns, combined with the starting parity, equals the tree's value. -/
theorem compileL_parity (x : ℕ → Bool) (c : ℕ) (hc : x c = true) :
    ∀ (t : BTree) (par sw : Bool) (p : Pos) (acc ta tb : ℕ),
      xor par (decide (((compileL t par c sw p acc ta tb).1.path x sw p acc).1.length % 2 = 1)) =
        t.eval x
  | .leaf b, par, sw, p, acc, ta, tb => by
    by_cases hb : b = par
    · simp [compileL, hb, DTree.path, BTree.eval]
    · have : b = !par := by cases b <;> cases par <;> simp_all
      subst this
      simp [compileL, DTree.path, hc, BTree.eval]
  | .br v lo hi, par, sw, p, acc, ta, tb => by
    simp only [compileL, DTree.path, BTree.eval]
    by_cases hv : x v = true
    · simp only [hv, ite_true, List.length_cons]
      have ih := compileL_parity x c hc hi (!par) (!sw)
        (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
        0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)
      rw [← ih]
      generalize ((compileL hi (!par) c (!sw) _ 0 _ _).1.path x (!sw) _ 0).1.length = n
      cases par <;> by_cases h : n % 2 = 1 <;> simp [h] <;> omega
    · simp only [hv, Bool.false_eq_true, ite_false]
      exact compileL_parity x c hc lo par sw p _ _ _

/-! ## All Boolean functions of two variables -/

/-- The truth-table tree of the two-variable function number `k` (bit `2a + b` of `k`). -/
def tt2 (k : Fin 16) : BTree :=
  .br 0 (.br 1 (.leaf (k.val.testBit 0)) (.leaf (k.val.testBit 1)))
    (.br 1 (.leaf (k.val.testBit 2)) (.leaf (k.val.testBit 3)))

/-- Input bits `a` (variable 0), `b` (variable 1) and the constant bit (variable 2). -/
def input2 (a b : Bool) : ℕ → Bool := fun i => if i = 0 then a else if i = 1 then b else true

/-- The compiled layout for function `k`. -/
def layout2 (k : Fin 16) : DTree := (compileL (tt2 k) false 2 true 0 0 1 1).1

/-- The arithmetic test passes for every two-variable function and every input. -/
theorem layout2_check : ∀ (k : Fin 16) (a b : Bool),
    stairCheck ((layout2 k).black (input2 a b))
        ((layout2 k).path (input2 a b) true 0 0).2.toFinset true 0
        ((layout2 k).path (input2 a b) true 0 0).1 = true ∧
      ∀ q ∈ ((layout2 k).path (input2 a b) true 0 0).2, 0 ≤ aC q := by
  decide +kernel

/-- **Every Boolean function of two variables, computed by the ant.** For each of the 16
functions and each input, the ant on the compiled layout ends on a highway, heading south-east
if and only if the function is true. -/
theorem two_var_checker (k : Fin 16) (a b : Bool) :
    ∃ T, IsHighway (seed.addBlack ((layout2 k).black (input2 a b))) T 104 ∧
      ((run (T + 104) (seed.addBlack ((layout2 k).black (input2 a b)))).pos -
        (run T (seed.addBlack ((layout2 k).black (input2 a b)))).pos = shiftSE ↔
          (tt2 k).eval (input2 a b) = true) := by
  obtain ⟨hcheck, hstart⟩ := layout2_check k a b
  have key := (layout2 k).correct (input2 a b) hcheck hstart
  refine ⟨_, key.1, ?_⟩
  rw [key.2]
  have hpar := compileL_parity (input2 a b) 2 rfl (tt2 k) false true 0 0 1 1
  simp only [Bool.false_xor] at hpar
  rw [← hpar]
  unfold layout2
  generalize ((compileL (tt2 k) false 2 true 0 0 1 1).1.path (input2 a b) true 0 0).1.length = n
  by_cases h : n % 2 = 0
  · have h1 : decide (n % 2 = 1) = false := decide_eq_false (by omega)
    rw [h1, ite_eq_left_of_eq_true _ _ (eq_true h)]
    decide
  · have h1 : decide (n % 2 = 1) = true := decide_eq_true (by omega)
    rw [h1, ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## All Boolean functions of three variables -/

/-- The truth-table tree of the three-variable function number `k` (bit `4a + 2b + c`). -/
def tt3 (k : Fin 256) : BTree :=
  .br 0 (.br 1 (.br 2 (.leaf (k.val.testBit 0)) (.leaf (k.val.testBit 1)))
              (.br 2 (.leaf (k.val.testBit 2)) (.leaf (k.val.testBit 3))))
        (.br 1 (.br 2 (.leaf (k.val.testBit 4)) (.leaf (k.val.testBit 5)))
              (.br 2 (.leaf (k.val.testBit 6)) (.leaf (k.val.testBit 7))))

/-- Input bits `a`, `b`, `c` (variables 0–2) and the constant bit (variable 3). -/
def input3c (a b c : Bool) : ℕ → Bool :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else true

def layout3 (k : Fin 256) : DTree := (compileL (tt3 k) false 3 true 0 0 1 1).1

/-- The arithmetic test passes for all 256 three-variable functions and all 8 inputs. This is
integer arithmetic on cell coordinates only (no ant steps), evaluated by `native_decide`. -/
theorem layout3_check : ∀ (k : Fin 256) (a b c : Bool),
    stairCheck ((layout3 k).black (input3c a b c))
        ((layout3 k).path (input3c a b c) true 0 0).2.toFinset true 0
        ((layout3 k).path (input3c a b c) true 0 0).1 = true ∧
      ∀ q ∈ ((layout3 k).path (input3c a b c) true 0 0).2, 0 ≤ aC q := by
  native_decide

/-- **Every Boolean function of three variables, computed by the ant.** -/
theorem three_var_checker (k : Fin 256) (a b c : Bool) :
    ∃ T, IsHighway (seed.addBlack ((layout3 k).black (input3c a b c))) T 104 ∧
      ((run (T + 104) (seed.addBlack ((layout3 k).black (input3c a b c)))).pos -
        (run T (seed.addBlack ((layout3 k).black (input3c a b c)))).pos = shiftSE ↔
          (tt3 k).eval (input3c a b c) = true) := by
  obtain ⟨hcheck, hstart⟩ := layout3_check k a b c
  have key := (layout3 k).correct (input3c a b c) hcheck hstart
  refine ⟨_, key.1, ?_⟩
  rw [key.2]
  have hpar := compileL_parity (input3c a b c) 3 rfl (tt3 k) false true 0 0 1 1
  simp only [Bool.false_xor] at hpar
  rw [← hpar]
  unfold layout3
  generalize ((compileL (tt3 k) false 3 true 0 0 1 1).1.path (input3c a b c) true 0 0).1.length = n
  by_cases h : n % 2 = 0
  · have h1 : decide (n % 2 = 1) = false := decide_eq_false (by omega)
    rw [h1, ite_eq_left_of_eq_true _ _ (eq_true h)]
    decide
  · have h1 : decide (n % 2 = 1) = true := decide_eq_true (by omega)
    rw [h1, ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

end Ant
