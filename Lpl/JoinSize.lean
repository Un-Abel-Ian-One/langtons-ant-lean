import Lpl.Final
import Lpl.EncSize

/-!
# How big the join trees make a program

* **`joinTree_width`**: if every level of `p` and its sinks have at most `B` nodes, every level of
  `joinTree p` has at most `2B`: a join level built from a level of `n` nodes into a level of `w`
  has at most `(2n + 3w) / 4` (`joins_length_le`);
* **`joinTree_levels`**: if moreover `2B ≤ 2^k + 3`, each level gets at most `k` join levels
  (each split takes the largest in-degree `D` to at most `(D + 3) / 2`, `maxDeg_joins_le`), so
  `joinTree p` has at most `(k + 1)` times as many levels.

**`antProgram_size`**: the layout that checks derivations of `φ` has levels of at most
`4 · 8^w + 2` nodes, and at most `(3w + 3)((w + 1)(4M + 76N + size φ · (depth φ + 4)) + 1)` levels:
polynomial in `2^w`, the number of lines and table nodes, and the size of `φ`.
-/

namespace Ant

namespace Program

/-! ## One split -/

theorem countP_lt_succ (w : ℕ) : ∀ L : List ℕ,
    L.countP (fun x => decide (x < w + 1)) = L.countP (fun x => decide (x < w)) + L.count w
  | [] => rfl
  | x :: L => by
    rw [List.countP_cons, List.countP_cons, List.count_cons, countP_lt_succ w L]
    by_cases h : x = w
    · subst h; simp; omega
    · by_cases h' : x < w
      · simp [h, h', show x < w + 1 by omega]; omega
      · simp [h, h', show ¬ x < w + 1 by omega]

/-- The in-degrees of the targets below `w` add up to at most the number of edges. -/
theorem sum_count_eq (L : List ℕ) : ∀ w,
    ((List.range w).map fun t => L.count t).sum = L.countP fun x => decide (x < w)
  | 0 => by simp
  | w + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_count_eq L w, countP_lt_succ]
    simp

theorem sum_count_le (L : List ℕ) (w : ℕ) :
    ((List.range w).map fun t => L.count t).sum ≤ L.length := by
  rw [sum_count_eq]; exact List.countP_le_length

/-- The joins of a level of `n` nodes into a level of `w`: at most `(2n + 3w) / 4`. -/
theorem joins_length_le (cur : List (ℕ × ℕ)) (w : ℕ) :
    4 * (split cur w).2.length ≤ 2 * cur.length + 3 * w := by
  rw [joins_length]
  have hs := sum_count_le (tgts cur) w
  rw [tgts_length] at hs
  suffices h : ∀ v, 4 * off cur v ≤ ((List.range v).map fun t => (tgts cur).count t).sum + 3 * v by
    have := h w; omega
  intro v
  induction v with
  | zero => simp [off]
  | succ v ih =>
    rw [off_succ, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nJoins, deg]
    omega

/-- **Each split at least halves the largest in-degree**, up to 3. -/
theorem maxDeg_joins_le (cur : List (ℕ × ℕ)) (w : ℕ) :
    maxDeg (split cur w).2 w ≤ (maxDeg cur w + 3) / 2 := by
  refine maxDeg_le _ fun t ht => ?_
  rw [deg_joins cur ht, nJoins]
  have := deg_le_maxDeg cur ht
  omega

/-! ## The chain -/

/-- **Every level of the chain has at most `2B` nodes**, if the level and the next have at most
`B`. -/
theorem joinParts_width (w B : ℕ) (hw : w ≤ B) :
    ∀ (f : ℕ) (cur : List (ℕ × ℕ)), cur.length ≤ 2 * B →
    ∀ lv ∈ joinParts w f cur, lv.length ≤ 2 * B
  | 0, cur, hc, lv, hlv => by
    simp only [joinParts, List.mem_singleton] at hlv; subst hlv; exact hc
  | f + 1, cur, hc, lv, hlv => by
    simp only [joinParts] at hlv
    split_ifs at hlv
    · rw [List.mem_singleton] at hlv; subst hlv; exact hc
    · rcases List.mem_cons.1 hlv with rfl | hlv
      · rw [split_fst_length]; exact hc
      · have := joins_length_le cur w
        exact joinParts_width w B hw f _ (by omega) lv hlv

/-- **At most `k + 1` levels in the chain** when the largest in-degree is at most `2^k + 3`. -/
theorem joinParts_length (w : ℕ) : ∀ (f k : ℕ) (cur : List (ℕ × ℕ)),
    maxDeg cur w ≤ 2 ^ k + 3 → (joinParts w f cur).length ≤ k + 1
  | 0, k, cur, _ => by simp [joinParts]
  | f + 1, k, cur, hD => by
    simp only [joinParts]
    split_ifs with h4
    · simp
    · rcases k with _ | k
      · simp at hD; omega
      · have := maxDeg_joins_le cur w
        have := joinParts_length w f k (split cur w).2 (by rw [pow_succ] at hD; omega)
        simp only [List.length_cons]
        omega

/-! ## The program -/

/-- **Every level of `joinTree p` has at most `2B` nodes** if every level of `p` and its sinks have
at most `B`. -/
theorem joinTree_width (p : Program) (B : ℕ) (hB : ∀ l ≤ p.levels.length, p.width l ≤ B) (n : ℕ) :
    (joinTree p).width n ≤ 2 * B := by
  rw [width_eq]
  split_ifs with hn
  · rw [joinTree_levels] at hn ⊢
    obtain ⟨k, hk, m, hm, rfl⟩ := flat_decompose _ n hn
    rw [partsList_length] at hk
    rw [partsList_getD p hk] at hm
    rw [← joinTree_levels, jt_level p hk hm]
    have hw : p.width k = (p.levels.getD k []).length := by simp [width, hk]
    have h1 := hB k hk.le
    have h2 := hB (k + 1) hk
    exact joinParts_width (p.width (k + 1)) B h2 _ (p.levels.getD k []) (by omega) _
      (getD_mem' hm [])
  · have := hB p.levels.length le_rfl
    rw [width_last] at this
    change p.sinks ≤ 2 * B
    omega

theorem sum_le_length_mul {n : ℕ} : ∀ l : List ℕ, (∀ x ∈ l, x ≤ n) → l.sum ≤ l.length * n
  | [], _ => by simp
  | x :: l, h => by
    have := sum_le_length_mul l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem maxDeg_le_length (cur : List (ℕ × ℕ)) (w : ℕ) : maxDeg cur w ≤ 2 * cur.length := by
  refine maxDeg_le _ fun t _ => ?_
  rw [deg, ← tgts_length]
  exact List.count_le_length

/-- **`joinTree p` has at most `k + 1` times as many levels as `p`** if every level of `p` has at
most `B` nodes and `2B ≤ 2^k + 3`. -/
theorem joinTree_levels_le (p : Program) (B k : ℕ) (hB : ∀ l < p.levels.length, p.width l ≤ B)
    (hk : 2 * B ≤ 2 ^ k + 3) : (joinTree p).levels.length ≤ p.levels.length * (k + 1) := by
  rw [jt_length, pos, List.take_of_length_le (by rw [partsList_length])]
  have : ∀ x ∈ (partsList p).map List.length, x ≤ k + 1 := by
    intro x hx
    simp only [partsList, List.map_map, List.mem_map, List.mem_range, Function.comp] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    refine joinParts_length _ _ _ _ ?_
    have := maxDeg_le_length (p.levels.getD l []) (p.width (l + 1))
    have := hB l hl
    have hw : p.width l = (p.levels.getD l []).length := by simp [width, hl]
    omega
  have := sum_le_length_mul _ this
  simpa [partsList] using this

end Program

namespace Dims

variable (d : Dims)

/-- **The layout that checks derivations of `φ` has polynomial size**: levels of at most
`4 · 8^w + 2` nodes, and at most `(3w + 3)((w + 1)(4M + 76N + size φ · (depth φ + 4)) + 1)`
levels. -/
theorem antProgram_size (hw3 : 3 ≤ d.w) (φ : Form) (hN : 0 < d.N) :
    (∀ n, (d.antProgram φ).width n ≤ 4 * 8 ^ d.w + 2) ∧
      (d.antProgram φ).levels.length ≤
        (3 * d.w + 3) * ((d.w + 1) * (4 * d.M + 76 * d.N + φ.size * (φ.depth + 4)) + 1) := by
  have hW : ∀ l ≤ (d.encProgram φ).levels.length,
      (d.encProgram φ).width l ≤ 2 * 8 ^ d.w + 1 := by
    intro l hl
    rw [Program.width_eq]
    split_ifs with h
    · rw [d.encProgram_width φ h, ← pow_mul, show 2 ^ (d.w * 3) = 8 ^ d.w by
        rw [mul_comm, pow_mul]; norm_num]
    · change 2 ≤ 2 * 8 ^ d.w + 1
      have := Nat.one_le_two_pow (n := 3 * d.w)
      rw [pow_mul] at this
      norm_num at this
      omega
  refine ⟨fun n => ?_, ?_⟩
  · have := Program.joinTree_width _ _ hW n
    simp only [antProgram]
    omega
  · have h8 : 2 * (2 * 8 ^ d.w + 1) ≤ 2 ^ (3 * d.w + 2) + 3 := by
      rw [pow_add, pow_mul]; norm_num; omega
    have := Program.joinTree_levels_le _ _ _ (fun l hl => hW l hl.le) h8
    have hL := d.encProgram_levels hw3 φ hN
    simp only [antProgram]
    calc _ ≤ (d.encProgram φ).levels.length * (3 * d.w + 2 + 1) := this
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul (by omega) hL

end Dims

end Ant
