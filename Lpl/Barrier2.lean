import Lpl.Barrier
import Lpl.HeadIff
import Lpl.EveryFunction
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The barrier over every finite abelian group

`no_linear_readout` (`Lpl/Barrier.lean`) rules out readouts that are linear over 𝔽₂. Here the
readout can take values in **any finite abelian group** `A`, and the verdict can be **any**
property `P` of the value:

* `ψ : Finset Pos → A` is **additive**: `ψ (S ∪ T) = ψ S + ψ T` whenever `S` and `T` are
  disjoint. Equivalently, `ψ S` is a sum of weights `w q ∈ A` over the black cells `q ∈ S`.
  Examples: the number of black cells mod `m`, weighted counts, coordinate sums mod `m`, and
  every 𝔽₂-linear map.
* `no_finite_abelian_readout`: there is no such `ψ` and `P` with "the highway runs south-east
  if and only if `P (ψ grid)`", for every grid whose ant ends on a period-104 highway.

The proof uses the ant's OR of `n = |A|` bits. The compiler lays it out as `n` switch cells,
one per bit, at distinct positions along the starting road and away from the seed
(`orComb_cells`). By pigeonhole, two of the `n + 1` "first `k` bits on" grids have the same
value under `ψ`, so some block of bits `j ≤ i < k` adds `0`. The input with exactly that block
on then has the same value as the all-zero input, but OR is `true` on one and `false` on the
other.

Finiteness is essential. Grids embed additively in the free abelian group on the cells
(`S ↦` its indicator), and any verdict is a property of that embedding. So no barrier of this
kind holds for all abelian groups.
-/

namespace Ant

/-- OR of variables `k, …, k+m-1`, as a comb: test each variable, accept as soon as one is
true. -/
def orComb : ℕ → ℕ → BTree
  | _, 0 => .leaf false
  | k, m + 1 => .br k (orComb (k + 1) m) (.leaf true)

theorem orComb_eval (x : ℕ → Bool) :
    ∀ m k, (orComb k m).eval x = decide (∃ i < m, x (k + i) = true)
  | 0, k => by simp [orComb, BTree.eval]
  | m + 1, k => by
    simp only [orComb, BTree.eval]
    rw [orComb_eval x m (k + 1)]
    by_cases hk : x k = true
    · simp only [hk, ite_true]
      exact (decide_eq_true ⟨0, by omega, by simpa using hk⟩).symm
    · simp only [hk, Bool.false_eq_true, ite_false]
      congr 1
      apply propext
      constructor
      · rintro ⟨i, hi, hx⟩; exact ⟨i + 1, by omega, by rwa [show k + (i + 1) = k + 1 + i by omega]⟩
      · rintro ⟨i, hi, hx⟩
        cases i with
        | zero => simp_all
        | succ i => exact ⟨i, by omega, by rwa [show k + 1 + i = k + (i + 1) by omega]⟩

/-- **The compiled OR comb is one switch cell per variable**, at distances along the road that
strictly increase. -/
theorem orComb_cells (c : ℕ) :
    ∀ m k acc ta tb, ∃ f : ℕ → ℕ, StrictMono f ∧ acc < f 0 ∧
      (compileL (orComb k m) false c true 0 acc ta tb).1.cells true 0 acc =
        (List.range m).map (fun i => (swCell true (adv true 0 (f i)), k + i, true))
  | 0, k, acc, ta, tb => by
    refine ⟨fun i => acc + 1 + i, fun a b h => by simp only; omega, by simp, ?_⟩
    simp [orComb, compileL, DTree.cells]
  | m + 1, k, acc, ta, tb => by
    obtain ⟨f', hmono, hlt, hcells⟩ := orComb_cells c m (k + 1)
      (acc + tickD (coordAlong true 0 acc) (ta * gap)) (ta + 1) tb
    have hd : 1 ≤ tickD (coordAlong true 0 acc) (ta * gap) := le_max_left _ _
    refine ⟨fun i => if i = 0 then acc + tickD (coordAlong true 0 acc) (ta * gap) else f' (i - 1),
      strictMono_nat_of_lt_succ fun i => ?_, by simp only [ite_true]; omega, ?_⟩
    · by_cases hi : i = 0
      · subst hi; simpa using hlt
      · simp only [hi, ite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        exact hmono (by omega)
    · simp only [orComb, compileL, ite_true, Bool.not_false, Bool.not_true, DTree.cells,
        List.nil_append]
      rw [hcells, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [ite_true, add_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ite_false, Nat.add_sub_cancel]
      congr 2
      omega

/-- The cell position at distance `d` along the road. -/
theorem swCell_adv (d : ℕ) : swCell true (adv true 0 d) = d • seedShift + cellL := by
  simp [swCell, adv, Motion.apply, rotate_zero]

theorem dot_cellL : dot cellL seedShift = 168 := by decide

/-- The OR layout's grid on input `x`: the seed plus the cells of the true variables. -/
theorem orGrid (n : ℕ) :
    ∃ P : ℕ → Pos, Function.Injective P ∧ (∀ i, P i ∉ seed.black) ∧
      ∀ x : ℕ → Bool, (compileL (orComb 0 n) false n true 0 0 1 1).1.black x =
        ((Finset.range n).filter (fun i => x i = true)).image P := by
  obtain ⟨f, hmono, -, hcells⟩ := orComb_cells n n 0 0 1 1
  refine ⟨fun i => swCell true (adv true 0 (f i)), fun i j h => ?_, fun i hi => ?_, ?_⟩
  · simp only [swCell_adv] at h
    have h2 := congrArg (fun q => dot q seedShift) h
    simp only [dot_add, dot_nsmul, show dot seedShift seedShift = 8 by decide] at h2
    exact hmono.injective (by exact_mod_cast (by linarith : (f i : ℤ) = f j))
  · have h1 := seed_black_reach _ hi
    simp only [swCell_adv, dot_add, dot_nsmul, show dot seedShift seedShift = 8 by decide,
      dot_cellL] at h1
    have : (0 : ℤ) ≤ f i := by positivity
    linarith
  · intro x
    ext q
    simp only [DTree.black, hcells, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_range, Finset.mem_image, Finset.mem_filter, Finset.mem_range, zero_add]
    constructor
    · rintro ⟨c, ⟨⟨i, hi, rfl⟩, hx⟩, rfl⟩
      exact ⟨i, ⟨hi, by simpa using hx⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hx⟩, rfl⟩
      exact ⟨_, ⟨⟨i, hi, rfl⟩, by simpa using hx⟩, rfl⟩

/-- **No readout through a finite abelian group predicts the verdict.** For any finite abelian
group `A`, any `ψ` from grids to `A` that adds up over disjoint sets of cells, and any property
`P` of `A`, it is false that every grid (written next to the seed) whose ant ends on a
period-104 highway runs south-east exactly when `P (ψ grid)`. -/
theorem no_finite_abelian_readout {A : Type*} [AddCommGroup A] [Finite A]
    (ψ : Finset Pos → A) (hψ : ∀ S T, Disjoint S T → ψ (S ∪ T) = ψ S + ψ T) (P : A → Prop) :
    ¬ ∀ (E : Finset Pos) (T : ℕ), IsHighway (seed.addBlack E) T 104 →
      ((run (T + 104) (seed.addBlack E)).pos - (run T (seed.addBlack E)).pos = shiftSE ↔
        P (ψ (seed.addBlack E).black)) := by
  intro h
  have _ := Fintype.ofFinite A
  set n := Fintype.card A
  obtain ⟨Pc, hinj, hseed, hblack⟩ := orGrid n
  -- the grid with the cells of the variables in `X`
  let G : Finset ℕ → Finset Pos := fun X => seed.black ∪ X.image Pc
  have hsplit : ∀ X Y : Finset ℕ, Disjoint X Y → ψ (G (X ∪ Y)) = ψ (G X) + ψ (Y.image Pc) := by
    intro X Y hXY
    have e : G (X ∪ Y) = G X ∪ Y.image Pc := by
      simp only [G, Finset.image_union, Finset.union_assoc]
    rw [e, hψ]
    rw [Finset.disjoint_left]
    intro q hq hqY
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hqY
    rcases Finset.mem_union.1 hq with hs | hx
    · exact hseed y hs
    · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hx
      rw [hinj hxy] at hx
      exact Finset.disjoint_left.1 hXY hx hy
  -- pigeonhole on the `n + 1` prefix grids
  obtain ⟨a, b, hab, hval⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n + 1) => ψ (G (Finset.range k))) (by simp only [Fintype.card_fin]; omega)
  obtain ⟨j, k, hjk, hkn, hjk_eq⟩ : ∃ j k : ℕ, j < k ∧ k ≤ n ∧
      ψ (G (Finset.range j)) = ψ (G (Finset.range k)) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hl | hl
    · exact ⟨a, b, hl, by omega, hval⟩
    · exact ⟨b, a, hl, by omega, hval.symm⟩
  have hrange : Finset.range k = Finset.range j ∪ (Finset.range k).filter (fun i => j ≤ i) := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]; omega
  have hdisj : Disjoint (Finset.range j) ((Finset.range k).filter (fun i => j ≤ i)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_filter] at h1 h2; omega
  have hblock : ψ (((Finset.range k).filter (fun i => j ≤ i)).image Pc) = 0 := by
    have := hsplit _ _ hdisj
    rw [← hrange, ← hjk_eq] at this
    exact (add_eq_left.1 this.symm)
  have hsame : ψ (G ((Finset.range k).filter (fun i => j ≤ i))) = ψ (G ∅) := by
    have := hsplit ∅ ((Finset.range k).filter (fun i => j ≤ i)) (Finset.disjoint_empty_left _)
    rw [Finset.empty_union, hblock, add_zero] at this
    exact this
  -- the two inputs: the block `j ≤ i < k`, and all zeros
  have verdict : ∀ b : Fin n → Bool, ∃ T, IsHighway
      (seed.addBlack ((compileL (orComb 0 n) false n true 0 0 1 1).1.black
        (encodeInput n b))) T 104 ∧
      (P (ψ (G ((Finset.range n).filter (fun i => encodeInput n b i = true)))) ↔
        ∃ i < n, encodeInput n b i = true) := by
    intro b
    obtain ⟨T, hH, hiff⟩ := ant_computes (orComb 0 n) n (encodeInput n b) (by simp [encodeInput])
    refine ⟨T, hH, ?_⟩
    have hgrid : (seed.addBlack ((compileL (orComb 0 n) false n true 0 0 1 1).1.black
        (encodeInput n b))).black =
          G ((Finset.range n).filter (fun i => encodeInput n b i = true)) := by
      simp only [State.addBlack, hblack, G]
    have := (h _ T hH).symm.trans hiff
    rw [hgrid, orComb_eval] at this
    simpa using this
  obtain ⟨T1, -, h1⟩ := verdict (fun i => decide (j ≤ i.val ∧ i.val < k))
  obtain ⟨T0, -, h0⟩ := verdict (fun _ => false)
  have f1 : (Finset.range n).filter (fun i =>
      encodeInput n (fun i : Fin n => decide (j ≤ i.val ∧ i.val < k)) i = true) =
        (Finset.range k).filter (fun i => j ≤ i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, encodeInput]
    constructor
    · rintro ⟨hi, he⟩; simp [hi] at he; omega
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by simp [show i < n by omega, h1, h2]⟩
  have f0 : (Finset.range n).filter (fun i => encodeInput n (fun _ : Fin n => false) i = true) =
      ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, encodeInput, Finset.notMem_empty,
      iff_false, not_and]
    intro hi; simp [hi]
  rw [f1] at h1
  rw [f0] at h0
  have hP1 : P (ψ (G ((Finset.range k).filter (fun i => j ≤ i)))) :=
    h1.2 ⟨j, by omega, by simp [encodeInput, show j < n by omega, hjk]⟩
  rw [hsame] at hP1
  obtain ⟨i, hi, hx⟩ := h0.1 hP1
  simp [encodeInput, hi] at hx

/-- `no_linear_readout` again, as a special case: an 𝔽₂-linear map adds up over disjoint sets,
because the symmetric difference of disjoint sets is their union. -/
theorem no_linear_readout' (ψ : Finset Pos → ZMod 2)
    (hψ : ∀ S T, ψ (symmDiff S T) = ψ S + ψ T) (k : ZMod 2) :
    ¬ ∀ (E : Finset Pos) (T : ℕ), IsHighway (seed.addBlack E) T 104 →
      ((run (T + 104) (seed.addBlack E)).pos - (run T (seed.addBlack E)).pos = shiftSE ↔
        ψ (seed.addBlack E).black + k = 1) :=
  no_finite_abelian_readout ψ (fun S T hST => by
    rw [← hψ, hST.symmDiff_eq_sup]) (fun a => a + k = 1)

end Ant
