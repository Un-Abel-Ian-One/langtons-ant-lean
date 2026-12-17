import Lpl.NodeFacts

/-!
# Where the compiler's edges end: the arithmetic

**`edge_end_ok`**: in every compiled program, edge `j` of channel `l` (for `j` below the number of
edges) ends exactly at its target head, the merge entry of its target node: no computation. The
compiler converts its lengths to natural numbers, so the point is that they are never negative:

* every level's place along is even (`along_even`): a frame's lane and along are exact
  (`laneOf_frame`, `alongOf_frame`);
* node exits and merge entries are fixed offsets from their node (`nodeOut_trans`,
  `laneOf_srcHead`, `laneOf_tgtHead`, …);
* the lowest track is at least 120 lanes above every source and target (`top_ge`), so the up
  and down counts `u`, `d` are at least 30 and 5;
* the next level is far enough along that the last road has at least 30 periods (`n_ge`).

**`edge_lengths`** states the lengths the compiler chooses, for the separation arguments.
-/

namespace Ant

namespace Program

theorem along_even (p : Program) : ∀ l, p.along l % 2 = 0
  | 0 => rfl
  | l + 1 => by
    have := along_even p l
    simp only [along, nextAlong]
    omega

theorem translate_mul (t : Pos) (m : Motion) : (⟨0, t⟩ : Motion) * m = ⟨m.rot, t + m.trans⟩ := by
  rw [mul_def, rotate_zero, zero_add]

theorem laneOf_frame (p : Program) (l i : ℕ) : laneOf (p.frame l i) = 2 * l + 500 * i := by
  have := p.along_even l
  simp only [laneOf, frame, frameAt]
  omega

theorem alongOf_frame (p : Program) (l i : ℕ) : alongOf (p.frame l i) = p.along l := by
  have := p.along_even l
  simp only [alongOf, frame, frameAt]
  omega

theorem frame_rot (p : Program) (l i : ℕ) : (p.frame l i).rot = 0 := rfl

theorem nodeOut_one_true : nodeOut 1 true = ⟨3, (56, -36)⟩ := by decide

theorem nodeOut_one_false : nodeOut 1 false = ⟨3, (40, -52)⟩ := by decide

theorem nodeOut_mul (g : Motion) (b : Bool) : nodeOut g b = g * nodeOut 1 b := by
  simp only [nodeOut, nodeSwitchFrame, one_mul, mul_assoc]

/-- The offset of exit `b` in lane: 20 for bit 1, -12 for bit 0. -/
def exitLane (b : Bool) : ℤ := if b then 20 else -12

/-- A head placed relative to a frame. -/
theorem frame_mul (p : Program) (l i : ℕ) (m : Motion) :
    (p.frame l i * m).rot = m.rot ∧
      laneOf (p.frame l i * m) = 2 * l + 500 * i + laneOf m ∧
      alongOf (p.frame l i * m) = p.along l + alongOf m := by
  have hl := p.laneOf_frame l i
  have ha := p.alongOf_frame l i
  rw [show p.frame l i = ⟨0, (p.frame l i).trans⟩ from rfl, translate_mul]
  simp only [laneOf, alongOf, Prod.fst_add, Prod.snd_add] at hl ha ⊢
  refine ⟨trivial, ?_, ?_⟩ <;> omega

theorem nodeOut_parts (b : Bool) :
    (nodeOut 1 b).rot = 3 ∧ laneOf (nodeOut 1 b) = exitLane b ∧ alongOf (nodeOut 1 b) = 92 := by
  cases b <;> decide

theorem mergeEntry_parts (k : ℕ) :
    (mergeEntry k).rot = 3 ∧ laneOf (mergeEntry k) = -140 - 2 * k ∧
      alongOf (mergeEntry k) = -160 := by
  simp only [mergeEntry, laneOf, alongOf]
  refine ⟨trivial, ?_, ?_⟩ <;> omega

/-- The source head of edge `j`: node `i`'s exit for bit `b`. -/
theorem srcHead_parts (p : Program) (l j : ℕ) :
    (p.srcHead l j).rot = 3 ∧
      laneOf (p.srcHead l j) =
        2 * l + 500 * ((p.srcs l).getD j (0, true, 0)).1 +
          exitLane ((p.srcs l).getD j (0, true, 0)).2.1 ∧
      alongOf (p.srcHead l j) = p.along l + 92 := by
  have h := p.frame_mul l ((p.srcs l).getD j (0, true, 0)).1
    (nodeOut 1 ((p.srcs l).getD j (0, true, 0)).2.1)
  have h2 := nodeOut_parts ((p.srcs l).getD j (0, true, 0)).2.1
  rw [srcHead, nodeOut_mul]
  exact ⟨h.1.trans h2.1, by rw [h.2.1, h2.2.1], by rw [h.2.2, h2.2.2]⟩

/-- The target head of edge `j`: merge entry `k` of node `t` of the next level. -/
theorem tgtHead_parts (p : Program) (l j : ℕ) :
    (p.tgtHead l j).rot = 3 ∧
      laneOf (p.tgtHead l j) =
        2 * (l + 1) + 500 * ((p.srcs l).getD j (0, true, 0)).2.2 - 140 - 2 * p.roadOf l j ∧
      alongOf (p.tgtHead l j) = p.along (l + 1) - 160 := by
  have h := p.frame_mul (l + 1) ((p.srcs l).getD j (0, true, 0)).2.2 (mergeEntry (p.roadOf l j))
  have h2 := mergeEntry_parts (p.roadOf l j)
  rw [tgtHead]
  exact ⟨h.1.trans h2.1, by rw [h.2.1, h2.2.1]; push_cast; ring, by rw [h.2.2, h2.2.2]; ring⟩

/-- Every merge road is 0, 16, 32 or 52. -/
theorem roadOf_mem (p : Program) (l j : ℕ) : p.roadOf l j ∈ entryRoads := by
  simp only [roadOf]
  generalize ((p.srcs l).take j).countP _ = c
  rcases c with _ | _ | _ | _ | c <;> simp [entryRoads]

theorem roadOf_cases (p : Program) (l j : ℕ) :
    p.roadOf l j = 0 ∨ p.roadOf l j = 16 ∨ p.roadOf l j = 32 ∨ p.roadOf l j = 52 := by
  have := p.roadOf_mem l j
  simpa [entryRoads] using this

theorem le_foldl_max_init (l : List ℤ) (a : ℤ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih => exact le_trans (le_max_left a x) (ih _)

theorem le_foldl_max {l : List ℤ} {x : ℤ} (hx : x ∈ l) (a : ℤ) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max_init l _)
    · exact ih hx _

/-- **The lowest track is at least 120 lanes above every source and target.** -/
theorem top_ge (p : Program) (l : ℕ) {j : ℕ} (hj : j < (p.srcs l).length) :
    laneOf (p.srcHead l j) + 120 ≤ p.top l ∧ laneOf (p.tgtHead l j) + 120 ≤ p.top l := by
  simp only [top]
  have := le_foldl_max (List.mem_map_of_mem (f := fun j =>
    max (laneOf (p.srcHead l j)) (laneOf (p.tgtHead l j))) (List.mem_range.2 hj))
    (max (laneOf (p.srcHead l 0)) (laneOf (p.tgtHead l 0)))
  constructor <;> omega

theorem length_flatMap_two {α β : Type} (f g : α → β) :
    ∀ l : List α, (l.flatMap fun x => [f x, g x]).length = 2 * l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_two f g l]
    simp only [List.length_cons, List.length_nil]
    omega

theorem srcs_length (p : Program) (l : ℕ) :
    (p.srcs l).length = 2 * (p.levels.getD l []).length := by
  have := length_flatMap_two (fun (e : (ℕ × ℕ) × ℕ) => (e.2, true, e.1.2))
    (fun e => (e.2, false, e.1.1)) (p.levels.getD l []).zipIdx
  rw [List.length_zipIdx] at this
  rw [← this]
  rfl

theorem lt_of_srcs {p : Program} {l j : ℕ} (hj : j < (p.srcs l).length) :
    l < p.levels.length ∧ p.width l = (p.levels.getD l []).length ∧ 1 ≤ p.width l := by
  rw [srcs_length] at hj
  have hl : l < p.levels.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hj
    simp at hj
  refine ⟨hl, by simp [width, hl], ?_⟩
  simp only [width, hl, ↓reduceIte]
  omega

theorem exitLane_cases (b : Bool) : exitLane b = 20 ∨ exitLane b = -12 := by
  cases b <;> simp [exitLane]

/-- **The lengths of edge `j` of channel `l`**: first road `30 j`, middle road `S`, up `u` to its
track at lane `T` (at least `64 j` above the lowest track, at most 3 more), down `d` to its
target's lane, and at least 30 periods on to the target. -/
theorem edge_lengths (p : Program) (l j : ℕ) (hj : j < (p.srcs l).length) :
    ∃ u d n : ℕ, ∃ T : ℤ,
      p.edge l j = edgePieces (30 * j) u (30 * ((p.srcs l).length - 1) + 10) d n ∧
      p.top l + 64 * j ≤ T ∧ T ≤ p.top l + 64 * j + 3 ∧
      laneOf (p.srcHead l j) + 74 + 4 * u = T ∧
      laneOf (p.tgtHead l j) + 100 + 4 * d = T ∧
      alongOf (p.srcHead l j) + 174 + 4 * (30 * j + (30 * ((p.srcs l).length - 1) + 10) + n) =
        alongOf (p.tgtHead l j) ∧
      30 ≤ n := by
  obtain ⟨hl, hw, hw1⟩ := lt_of_srcs hj
  have hs := p.srcHead_parts l j
  have ht := p.tgtHead_parts l j
  have htop := p.top_ge l hj
  have hE := p.srcs_length l
  have hx := exitLane_cases ((p.srcs l).getD j (0, true, 0)).2.1
  have hk := p.roadOf_cases l j
  have hA : p.along (l + 1) = nextAlong (p.along l) (2 * p.width l) := rfl
  simp only [nextAlong] at hA
  rw [hw] at hA
  simp only [edge]
  refine ⟨_, _, _, p.top l + 64 * j + (laneOf (p.srcHead l j) + 74 - (p.top l + 64 * j)) % 4, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> omega

/-- **Every edge of a compiled program ends exactly at its target.** -/
theorem edge_end_ok (p : Program) (l j : ℕ) (hj : j < (p.srcs l).length) :
    routeEnd (p.edge l j) (p.srcHead l j) = p.tgtHead l j := by
  obtain ⟨u, d, n, T, he, -, -, hu, hd, hn, -⟩ := p.edge_lengths l j hj
  have hs := (p.srcHead_parts l j).1
  have ht := (p.tgtHead_parts l j).1
  rw [he]
  generalize p.srcHead l j = S at hs hu hn ⊢
  generalize p.tgtHead l j = G at ht hd hn ⊢
  obtain ⟨r, t⟩ := S
  obtain ⟨r', t'⟩ := G
  simp only at hs ht
  subst hs ht
  rw [edge_end]
  simp only [laneOf, alongOf] at hu hd hn
  congr 1
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega

end Program

end Ant
