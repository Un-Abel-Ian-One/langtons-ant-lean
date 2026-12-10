import Lpl.Stair
import Lpl.Checker3

/-!
# Decision trees of switches: the general checker theorem

A `DTree` node says: drive `d` periods to a switch for the literal "`x v = pol`". If the
literal is true the switch cell is black and the ant **turns** (continuing in `t`); otherwise
it is white and the ant drives on (continuing in `s`). The input `x` is written into the grid
as the switch cells of the true literals.

* `stairCheck`: a Boolean test made only of integer inequalities. Every road, collision
  and final ray lies in a known box in the `(aC, bC)` coordinates, and a cell outside the box
  is safe. `stairCheck_sound`: the test implies the staircase conditions.
* `DTree.correct`: **the general checker theorem.** If the test passes for input `x`, the ant
  ends on a highway, south-west after an even number of turns and south-east after an odd
  number.
* `phi3_checker`: the satisfiability checker for `phi3`, now as a parity tree, verified for
  all 8 inputs **through the general theorem**, by arithmetic on cell coordinates, without
  simulating the ant.
-/

set_option linter.style.native false

namespace Ant

/-! ## Gadget reach (finite facts about the two model runs) -/

theorem modelL_bC : ∀ q ∈ traj (seed.addBlack {cellL}) 2599, -18 ≤ bC q ∧ bC q ≤ 38 := by
  native_decide
theorem modelR_aC : ∀ q ∈ traj (seed.addBlack {cellR}) 7811, aC q ≤ 204 := by native_decide
theorem modelR_bC_lo : ∀ q ∈ traj (seed.addBlack {cellR}) 7811, -46 ≤ bC q := by native_decide

/-! ## Boxes around roads and collisions -/

theorem seed_road_aC_le {d i : ℕ} (hi : i < d * 104) : aC (run i seed).pos ≤ 8 * d + 20 := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 104 ∧ i = j * 104 + r :=
    ⟨i / 104, i % 104, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod' i 104).symm⟩
  have hj : j < d := by
    by_contra h
    have : d ≤ j := not_lt.mp h
    nlinarith
  rw [seed_pos, aC_add, aC_nsmul]
  have h1 : aC (run r seed).pos ≤ 20 := seed_first_period_reach r hr
  have : (j : ℤ) < d := by exact_mod_cast hj
  linarith

/-- Is `o` outside the box `[a₁, a₂] × [b₁, b₂]`? -/
def boxOut (o : Pos) (a₁ a₂ b₁ b₂ : ℤ) : Prop :=
  aC o < a₁ ∨ a₂ < aC o ∨ bC o < b₁ ∨ b₂ < bC o

/-- `o` is off the road of `d` periods from the head `(sw, p)`. -/
def straightOut (sw : Bool) (p : Pos) (d : ℕ) (o : Pos) : Prop :=
  if sw then boxOut o (aC p) (aC p + 8 * d + 20) (bC p - 6) (bC p + 14)
  else boxOut o (aC p - 14) (aC p + 6) (bC p) (bC p + 8 * d + 20)

/-- `o` is outside the collision zone of the turn at the head `(sw, p)`. -/
def collOut (sw : Bool) (p : Pos) (o : Pos) : Prop :=
  if sw then boxOut o (aC p) (aC p + 172) (bC p - 18) (bC p + 38)
  else boxOut o (aC p - 106) (aC p + 46) (bC p) (bC p + 204)

/-- `o` is off the final road (and pattern) of the head `(sw, p)`. -/
def finalOut (sw : Bool) (p : Pos) (o : Pos) : Prop :=
  if sw then aC o < aC p ∨ bC o < bC p - 6 ∨ bC p + 14 < bC o
  else bC o < bC p ∨ aC o < aC p - 14 ∨ aC p + 6 < aC o

/-- `q` is ahead of the head `(sw, p)`. -/
def aheadP (sw : Bool) (p q : Pos) : Prop := if sw then aC p ≤ aC q else bC p ≤ bC q

instance (o : Pos) (a₁ a₂ b₁ b₂ : ℤ) : Decidable (boxOut o a₁ a₂ b₁ b₂) := by
  unfold boxOut; infer_instance
instance (sw : Bool) (p : Pos) (d : ℕ) (o : Pos) : Decidable (straightOut sw p d o) := by
  unfold straightOut; infer_instance
instance (sw : Bool) (p o : Pos) : Decidable (collOut sw p o) := by
  unfold collOut; infer_instance
instance (sw : Bool) (p o : Pos) : Decidable (finalOut sw p o) := by
  unfold finalOut; infer_instance
instance (sw : Bool) (p q : Pos) : Decidable (aheadP sw p q) := by
  unfold aheadP; infer_instance

theorem aheadP_iff (sw : Bool) (p q : Pos) : aheadP sw p q ↔ headHalf (head sw p) q := by
  cases sw
  · simp [aheadP, head, headHalf_SE]
  · simp [aheadP, head, headHalf_SW]

/-! ## Heads, switch cells and turns -/

def adv (sw : Bool) (p : Pos) (d : ℕ) : Pos :=
  if sw then p + d • seedShift else p + rotate 3 (d • seedShift)

def swCell (sw : Bool) (q : Pos) : Pos :=
  if sw then (⟨0, q⟩ : Motion).apply cellL else (⟨3, q⟩ : Motion).apply cellR

def turnPos (sw : Bool) (q : Pos) : Pos :=
  if sw then q + gL.trans else q + rotate 3 gR.trans

/-! ## The arithmetic test and its soundness -/

/-- **The staircase test**: integer inequalities only. -/
def stairCheck (O : Finset Pos) : Finset Pos → Bool → Pos → List ℕ → Bool
  | _, sw, p, [] => decide (∀ o ∈ O, finalOut sw p o)
  | K, sw, p, d :: ds =>
    decide (∀ o ∈ O, straightOut sw p d o) &&
    decide (∀ k ∈ K, aheadP sw (adv sw p d) k) &&
    decide (swCell sw (adv sw p d) ∈ K) &&
    decide (∀ o ∈ O.erase (swCell sw (adv sw p d)), collOut sw (adv sw p d) o) &&
    decide (∀ k ∈ K.erase (swCell sw (adv sw p d)), aheadP (!sw) (turnPos sw (adv sw p d)) k) &&
    stairCheck O (K.erase (swCell sw (adv sw p d))) (!sw) (turnPos sw (adv sw p d)) ds

theorem final_sound {sw : Bool} {p : Pos} {O : Finset Pos} (h : ∀ o ∈ O, finalOut sw p o) :
    (∀ n, (head sw p).apply (run n seed).pos ∉ O) ∧
      (∀ e ∈ O, e ∉ (seed.move (head sw p)).black) := by
  cases sw
  · refine ⟨fun n hm => ?_, fun e he hp => ?_⟩
    · have hout := h _ hm
      simp only [finalOut, Bool.false_eq_true, ite_false, head, apply_SE, aC_add, aC_rot3,
        bC_add, bC_rot3] at hout
      have := seed_road_aC n; have := seed_road_bC n
      rcases hout with h1 | h1 | h1 <;> omega
    · simp only [head, Bool.false_eq_true, ite_false, State.move, Finset.mem_image] at hp
      obtain ⟨q₀, hq₀, rfl⟩ := hp
      have hout := h _ he
      simp only [finalOut, Bool.false_eq_true, ite_false, apply_SE, aC_add, aC_rot3, bC_add,
        bC_rot3] at hout
      have := seed_black_ahead q₀ hq₀; have := seed_black_bC q₀ hq₀
      unfold aC at *
      rcases hout with h1 | h1 | h1 <;> omega
  · refine ⟨fun n hm => ?_, fun e he hp => ?_⟩
    · have hout := h _ hm
      simp only [finalOut, ite_true, head, apply_SW, aC_add, bC_add] at hout
      have := seed_road_aC n; have := seed_road_bC n
      rcases hout with h1 | h1 | h1 <;> omega
    · simp only [head, ite_true, State.move, Finset.mem_image] at hp
      obtain ⟨q₀, hq₀, rfl⟩ := hp
      have hout := h _ he
      simp only [finalOut, ite_true, apply_SW, aC_add, bC_add] at hout
      have := seed_black_ahead q₀ hq₀; have := seed_black_bC q₀ hq₀
      unfold aC at *
      rcases hout with h1 | h1 | h1 <;> omega

/-- **The test is sound**: if it passes, the staircase conditions hold. -/
theorem stairCheck_sound (O : Finset Pos) :
    ∀ (ds : List ℕ) (sw : Bool) (p : Pos) (K : Finset Pos),
    stairCheck O K sw p ds = true → StairOK O K sw p ds
  | [], sw, p, K, h => by
    simp only [stairCheck, decide_eq_true_eq] at h
    exact final_sound h
  | d :: ds, true, p, K, h => by
    simp only [stairCheck, Bool.and_eq_true, decide_eq_true_eq, adv, swCell, turnPos, ite_true,
      Bool.not_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    refine ⟨fun i hi hm => ?_, fun q hq => ?_, h3, fun i hi hm => ?_, fun q hq => ?_,
      stairCheck_sound O ds false _ _ h6⟩
    · have hout := h1 _ hm
      simp only [straightOut, ite_true, boxOut, apply_SW, aC_add, bC_add] at hout
      have := seed_road_aC i; have := seed_road_bC i; have := seed_road_aC_le hi
      rcases hout with h | h | h | h <;> omega
    · exact (aheadP_iff true _ q).1 (h2 q hq)
    · have hout := h4 _ hm
      simp only [collOut, ite_true, boxOut, apply_SW, aC_add, bC_add] at hout
      have := modelL_reads _ (mem_traj hi); have := modelL_bC _ (mem_traj hi)
      have := modelL_aC _ (Finset.mem_union_right _ (List.mem_toFinset.2 (mem_traj hi)))
      unfold aC at *
      rcases hout with h | h | h | h <;> omega
    · exact (aheadP_iff false _ q).1 (h5 q hq)
  | d :: ds, false, p, K, h => by
    simp only [stairCheck, Bool.and_eq_true, decide_eq_true_eq, adv, swCell, turnPos,
      Bool.false_eq_true, ite_false, Bool.not_false] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    refine ⟨fun i hi hm => ?_, fun q hq => ?_, h3, fun i hi hm => ?_, fun q hq => ?_,
      stairCheck_sound O ds true _ _ h6⟩
    · have hout := h1 _ hm
      simp only [straightOut, Bool.false_eq_true, ite_false, boxOut, apply_SE, aC_add, aC_rot3,
        bC_add, bC_rot3] at hout
      have := seed_road_aC i; have := seed_road_bC i; have := seed_road_aC_le hi
      rcases hout with h | h | h | h <;> omega
    · exact (aheadP_iff false _ q).1 (h2 q hq)
    · have hout := h4 _ hm
      simp only [collOut, Bool.false_eq_true, ite_false, boxOut, apply_SE, aC_add, aC_rot3,
        bC_add, bC_rot3] at hout
      have := modelR_reads _ (mem_traj hi); have := modelR_bC _ (mem_traj hi)
      have := modelR_aC _ (mem_traj hi); have := modelR_bC_lo _ (mem_traj hi)
      unfold aC at *
      rcases hout with h | h | h | h <;> omega
    · exact (aheadP_iff true _ q).1 (h5 q hq)

/-! ## Decision trees -/

/-- A decision tree of switches. -/
inductive DTree
  | leaf
  | node (v : ℕ) (pol : Bool) (d : ℕ) (t s : DTree)

namespace DTree

/-- All switch cells, with their literals, for a head facing `sw` whose last turn was at `p`,
`acc` periods ago. -/
def cells : DTree → Bool → Pos → ℕ → List (Pos × ℕ × Bool)
  | leaf, _, _, _ => []
  | node v pol d t s, sw, p, acc =>
    (swCell sw (adv sw p (acc + d)), v, pol) ::
      (t.cells (!sw) (turnPos sw (adv sw p (acc + d))) 0 ++ s.cells sw p (acc + d))

/-- The input `x` written into the grid: the switch cells of the true literals. -/
def black (T : DTree) (x : ℕ → Bool) : Finset Pos :=
  (((T.cells true 0 0).filter (fun c => x c.2.1 == c.2.2)).map Prod.fst).toFinset

/-- The staircase taken by input `x`: the distances between turns, and the switch cells used. -/
def path : DTree → (ℕ → Bool) → Bool → Pos → ℕ → List ℕ × List Pos
  | leaf, _, _, _, _ => ([], [])
  | node v pol d t s, x, sw, p, acc =>
    if x v = pol then
      ((acc + d) :: (t.path x (!sw) (turnPos sw (adv sw p (acc + d))) 0).1,
        swCell sw (adv sw p (acc + d)) :: (t.path x (!sw) (turnPos sw (adv sw p (acc + d))) 0).2)
    else s.path x sw p (acc + d)

/-- Every switch cell on the path of `x` is one of the tree's cells with a true literal. -/
theorem path_cells : ∀ (T : DTree) (x : ℕ → Bool) (sw : Bool) (p : Pos) (acc : ℕ),
    ∀ q ∈ (T.path x sw p acc).2, ∃ c ∈ T.cells sw p acc, c.1 = q ∧ x c.2.1 = c.2.2
  | leaf, _, _, _, _ => by simp [path]
  | node v pol d t s, x, sw, p, acc => by
    intro q hq
    unfold path at hq
    split_ifs at hq with hx
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨_, List.mem_cons_self .., rfl, hx⟩
      · obtain ⟨c, hc, h1, h2⟩ := path_cells t x _ _ _ q hq
        exact ⟨c, List.mem_cons_of_mem _ (List.mem_append_left _ hc), h1, h2⟩
    · obtain ⟨c, hc, h1, h2⟩ := path_cells s x _ _ _ q hq
      exact ⟨c, List.mem_cons_of_mem _ (List.mem_append_right _ hc), h1, h2⟩

theorem path_subset_black (T : DTree) (x : ℕ → Bool) :
    (T.path x true 0 0).2.toFinset ⊆ T.black x := by
  intro q hq
  obtain ⟨c, hc, rfl, hx⟩ := path_cells T x true 0 0 q (List.mem_toFinset.1 hq)
  simp only [black, List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨c, ⟨hc, by simp [hx]⟩, rfl⟩

/-- **The general checker theorem.** If the arithmetic test passes for input `x`, the ant on
the grid with `x` written into it ends on a highway: south-west after an even number of turns,
south-east after an odd number. -/
theorem correct (T : DTree) (x : ℕ → Bool)
    (hcheck : stairCheck (T.black x) (T.path x true 0 0).2.toFinset true 0
      (T.path x true 0 0).1 = true)
    (hstart : ∀ q ∈ (T.path x true 0 0).2, 0 ≤ aC q) :
    IsHighway (seed.addBlack (T.black x))
        (pathTime (stairGadgets true (T.path x true 0 0).1)) 104 ∧
      (run (pathTime (stairGadgets true (T.path x true 0 0).1) + 104)
          (seed.addBlack (T.black x))).pos -
        (run (pathTime (stairGadgets true (T.path x true 0 0).1)) (seed.addBlack (T.black x))).pos =
        if (T.path x true 0 0).1.length % 2 = 0 then seedShift else shiftSE :=
  stair_correct _ _ _ (path_subset_black T x)
    (fun q hq => (headHalf_one q).2 (hstart q (List.mem_toFinset.1 hq)))
    (stairCheck_sound _ _ _ _ _ hcheck)

end DTree

/-! ## The satisfiability checker as a parity tree -/

/-- Read `a` (variable 0), then `b` (1), then `c` (2); turn exactly when the literal holds.
The number of turns is odd exactly when `phi3 a b c` holds. -/
def phiTree : DTree :=
  .node 0 true 15
    (.node 1 true 15 .leaf (.node 2 false 15 .leaf .leaf))
    (.node 1 true 15 (.node 2 true 15 .leaf .leaf) .leaf)

def input3 (a b c : Bool) : ℕ → Bool := fun i => if i = 0 then a else if i = 1 then b else c

/-- **The ant checks satisfiability proofs for `phi3`, via the general theorem.** For every
assignment, the ant ends on a highway, heading south-east if and only if the assignment
satisfies `phi3`. The verification is arithmetic on five cell coordinates per input; no ant
steps are simulated beyond the two gadget models. -/
theorem phi3_checker (a b c : Bool) :
    ∃ T, IsHighway (seed.addBlack (phiTree.black (input3 a b c))) T 104 ∧
      ((run (T + 104) (seed.addBlack (phiTree.black (input3 a b c)))).pos -
        (run T (seed.addBlack (phiTree.black (input3 a b c)))).pos = shiftSE ↔
          phi3 a b c = true) := by
  have key := phiTree.correct (input3 a b c)
    (by cases a <;> cases b <;> cases c <;> decide)
    (by cases a <;> cases b <;> cases c <;> decide)
  refine ⟨_, key.1, ?_⟩
  rw [key.2]
  cases a <;> cases b <;> cases c <;> decide

end Ant
