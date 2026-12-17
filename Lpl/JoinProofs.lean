import Lpl.JoinTree
import Lpl.Joins

/-!
# Join trees are well formed and compute the same

* **`wellFormed_of`**: a program is well formed when level 0 has a node, every successor exists,
  and no node has more than four incoming edges (`deg ≤ 4`);
* one **`split`**: the level sent to the joins has in-degree at most 4 (`deg_split_le`: edges into
  one join have distinct ranks in one block of four), the joins' successors exist, and the joins
  have fewer incoming edges per target than the level had (`maxDeg_joins_lt`);
* a node of the split level, on either bit, reaches a join that sends both bits to where the
  original edge went (`split_step`).

So, for every program whose level 0 has a node and whose successors exist:
**`joinTree_wellFormed`**, **`joinTree_eval`** (the program with join trees computes the same), and
**`reads_joinTree`**: the ant runs it, whatever its in-degree.
-/

namespace Ant

namespace Program

/-! ## Lists -/

theorem le_foldl_max_nat_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih => exact le_trans (le_max_left a x) (ih _)

theorem le_foldl_max_nat {l : List ℕ} {x : ℕ} (hx : x ∈ l) (a : ℕ) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max_nat_init l _)
    · exact ih hx _

theorem foldl_max_nat_le {l : List ℕ} {a b : ℕ} (ha : a ≤ b) (h : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons y l ih =>
    exact ih (max_le ha (h y List.mem_cons_self)) fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem deg_le_maxDeg (cur : List (ℕ × ℕ)) {w t : ℕ} (ht : t < w) : deg cur t ≤ maxDeg cur w :=
  le_foldl_max_nat (List.mem_map_of_mem (List.mem_range.2 ht)) 0

theorem maxDeg_le (cur : List (ℕ × ℕ)) {w b : ℕ} (h : ∀ t < w, deg cur t ≤ b) :
    maxDeg cur w ≤ b := by
  refine foldl_max_nat_le (Nat.zero_le _) fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact h t (List.mem_range.1 ht)

theorem tgts_length (cur : List (ℕ × ℕ)) : (tgts cur).length = 2 * cur.length := by
  exact length_flatMap_two (fun s : ℕ × ℕ => s.2) (fun s => s.1) cur

/-- Edge `2i` is node `i`'s bit-1 edge, edge `2i + 1` its bit-0 edge. -/
theorem tgts_getD (cur : List (ℕ × ℕ)) {j : ℕ} (hj : j < 2 * cur.length) :
    (tgts cur).getD j 0 =
      if j % 2 = 0 then (cur.getD (j / 2) (0, 0)).2 else (cur.getD (j / 2) (0, 0)).1 :=
  getD_flatMap_pair (fun s : ℕ × ℕ => s.2) (fun s => s.1) 0 (0, 0) cur j hj

/-- Node `i`'s edge for bit `b`. -/
theorem tgts_getD_node (cur : List (ℕ × ℕ)) {i : ℕ} (hi : i < cur.length) (b : Bool) :
    (tgts cur).getD (2 * i + if b then 0 else 1) 0 =
      if b then (cur.getD i (0, 0)).2 else (cur.getD i (0, 0)).1 := by
  cases b
  · change (tgts cur).getD (2 * i + 1) 0 = (cur.getD i (0, 0)).1
    rw [tgts_getD _ (by omega), ite_neg' (by omega), show (2 * i + 1) / 2 = i by omega]
  · change (tgts cur).getD (2 * i + 0) 0 = (cur.getD i (0, 0)).2
    rw [tgts_getD _ (by omega), ite_pos' (by omega), show (2 * i + 0) / 2 = i by omega]

/-! ## Well-formedness -/

/-- The targets of a program's edges are those of its level. -/
theorem zipIdx_tgts (L : List (ℕ × ℕ)) : ∀ n,
    ((L.zipIdx n).flatMap fun e => [e.1.2, e.1.1]) = tgts L := by
  induction L with
  | nil => intro n; rfl
  | cons x L ih => intro n; simp [List.zipIdx_cons, tgts, ih (n + 1)]

theorem srcs_tgts (p : Program) (l : ℕ) : (p.srcs l).map (·.2.2) = tgts (p.levels.getD l []) := by
  rw [← zipIdx_tgts _ 0]
  simp only [srcs, List.map_flatMap]
  rfl

/-- In-degree, as `wellFormed` counts it. -/
theorem roadsIn_deg (p : Program) (l t : ℕ) :
    (p.roadsIn (l + 1) t).length = deg (p.levels.getD l []) t := by
  rw [roadsIn_length, deg, ← srcs_tgts, List.count, List.countP_map]
  rfl

/-- **A program is well formed** when level 0 has a node, every successor exists and no node has
more than four incoming edges. -/
theorem wellFormed_of (p : Program) (h0 : 0 < p.width 0)
    (hr : ∀ l < p.levels.length, ∀ s ∈ p.levels.getD l [],
      s.1 < p.width (l + 1) ∧ s.2 < p.width (l + 1))
    (hd : ∀ l < p.levels.length, ∀ t < p.width (l + 1), deg (p.levels.getD l []) t ≤ 4) :
    p.wellFormed = true := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨h0, fun l hl i hi b _ => ?_⟩, fun l hl t ht => ?_⟩
  · have hw : p.width l = (p.levels.getD l []).length := by simp [width, hl]
    have hlen := p.srcs_length l
    have hj : (2 * i + if b then 0 else 1) < (p.srcs l).length := by cases b <;> simp <;> omega
    have htg : p.tgtOf l (2 * i + if b then 0 else 1) =
        if b then ((p.levels.getD l []).getD i (0, 0)).2
        else ((p.levels.getD l []).getD i (0, 0)).1 := by
      rw [tgtOf_eq, ← getD_map_lt hj (·.2.2) 0, srcs_tgts, tgts_getD_node _ (by omega)]
    have hmem : (p.levels.getD l []).getD i (0, 0) ∈ p.levels.getD l [] :=
      getD_mem' (by omega) _
    refine ⟨⟨hj, htg⟩, ?_⟩
    rw [htg]
    cases b
    · exact (hr l hl _ hmem).1
    · exact (hr l hl _ hmem).2
  · rw [roadsIn_deg]
    exact hd l hl t ht

/-! ## One split -/

section Split

variable (cur : List (ℕ × ℕ)) (w : ℕ)

theorem count_eq_countP (L : List ℕ) (t : ℕ) : L.count t = L.countP (· == t) := rfl

/-- An edge's rank is below its target's in-degree. -/
theorem rank_lt_deg {j : ℕ} (hj : j < (tgts cur).length) :
    rank cur j < deg cur ((tgts cur).getD j 0) := by
  have h := countP_take_le (· == (tgts cur).getD j 0) (tgts cur) hj
    (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj])
  simp only [rank, deg, count_eq_countP]
  omega

/-- Edges into the same target have increasing ranks. -/
theorem rank_lt_rank {j j' : ℕ} (hjj : j < j') (hj' : j' < (tgts cur).length)
    (ht : (tgts cur).getD j 0 = (tgts cur).getD j' 0) : rank cur j < rank cur j' := by
  have hj : j < (tgts cur).length := by omega
  have hgj : (tgts cur)[j] = (tgts cur).getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have h := countP_take_lt (· == (tgts cur).getD j' 0) (tgts cur) hjj hj
    (by simp only [hgj, ht, beq_self_eq_true])
  simp only [rank, count_eq_countP, ← ht] at h ⊢
  rw [ht] at h ⊢
  omega

theorem off_succ (t : ℕ) : off cur (t + 1) = off cur t + nJoins cur t := by
  simp [off, List.range_succ]

theorem off_mono {t t' : ℕ} (h : t ≤ t') : off cur t ≤ off cur t' := by
  induction t' with
  | zero => rw [show t = 0 by omega]
  | succ t' ih =>
    rcases Nat.lt_or_ge t (t' + 1) with h' | h'
    · have := ih (by omega); rw [off_succ]; omega
    · rw [show t = t' + 1 by omega]

theorem off_sep {t t' : ℕ} (h : t < t') : off cur t + nJoins cur t ≤ off cur t' := by
  rw [← off_succ]; exact off_mono cur h

/-- The join of edge `j` is one of its target's. -/
theorem joinOf_bounds {j : ℕ} (hj : j < (tgts cur).length) :
    off cur ((tgts cur).getD j 0) ≤ joinOf cur j ∧
      joinOf cur j < off cur ((tgts cur).getD j 0) + nJoins cur ((tgts cur).getD j 0) := by
  have := rank_lt_deg cur hj
  simp only [joinOf, nJoins]
  omega

theorem tgts_range_map (n : ℕ) (f : ℕ → ℕ) :
    tgts ((List.range n).map fun i => (f (2 * i + 1), f (2 * i))) =
      (List.range (2 * n)).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      List.range_succ, List.range_succ, List.map_append, List.map_append, tgts,
      List.flatMap_append, ← tgts, ih]
    simp

/-- The targets of the split level: edge `j` goes to its join. -/
theorem tgts_split : tgts (split cur w).1 = (List.range (tgts cur).length).map (joinOf cur) := by
  rw [tgts_length]; exact tgts_range_map _ _

/-- **No join gets more than four edges.** -/
theorem deg_split_le (x : ℕ) : deg (split cur w).1 x ≤ 4 := by
  rw [deg, tgts_split, List.count, List.countP_map, List.countP_eq_length_filter]
  set F := (List.range (tgts cur).length).filter ((· == x) ∘ joinOf cur) with hF
  have hmem : ∀ j ∈ F, j < (tgts cur).length ∧ joinOf cur j = x := by
    intro j hj
    rw [hF, List.mem_filter, List.mem_range] at hj
    simpa using hj
  have hnd : (F.map fun j => rank cur j % 4).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) (List.nodup_range.filter _)
    obtain ⟨ha1, ha2⟩ := hmem a ha
    obtain ⟨hb1, hb2⟩ := hmem b hb
    have hba := joinOf_bounds cur ha1
    have hbb := joinOf_bounds cur hb1
    have ht : (tgts cur).getD a 0 = (tgts cur).getD b 0 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := off_sep cur h; omega
      · have := off_sep cur h; omega
    have hq : rank cur a / 4 = rank cur b / 4 := by
      simp only [joinOf] at ha2 hb2; rw [ht] at ha2; omega
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := rank_lt_rank cur h hb1 ht; omega
    · have := rank_lt_rank cur h ha1 ht.symm; omega
  have hsub : (F.map fun j => rank cur j % 4) ⊆ List.range 4 := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    exact List.mem_range.2 (Nat.mod_lt _ (by norm_num))
  have := (hnd.subperm hsub).length_le
  simpa using this

theorem joins_succ (w : ℕ) :
    (split cur (w + 1)).2 = (split cur w).2 ++ List.replicate (nJoins cur w) (w, w) := by
  simp [split, List.range_succ, List.flatMap_append]

theorem joins_length : ∀ w, (split cur w).2.length = off cur w
  | 0 => rfl
  | w + 1 => by rw [joins_succ, List.length_append, joins_length w, off_succ]; simp

/-- **Join `g` of target `t`** sends both bits to `t`. -/
theorem joins_getD : ∀ {w t g : ℕ}, t < w → g < nJoins cur t →
    (split cur w).2.getD (off cur t + g) (0, 0) = (t, t)
  | 0, _, _, ht, _ => by omega
  | w + 1, t, g, ht, hg => by
    rw [joins_succ]
    rcases Nat.lt_or_ge t w with h | h
    · have hlt : off cur t + g < ((split cur w).2).length := by
        rw [joins_length]; have := off_sep cur h; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact joins_getD h hg
    · obtain rfl : t = w := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [joins_length]; omega),
        joins_length, show off cur t + g - off cur t = g by omega, List.getElem?_replicate]
      simp [hg]

theorem joins_lt {s : ℕ × ℕ} (hs : s ∈ (split cur w).2) : s.1 < w ∧ s.2 < w := by
  simp only [split, List.mem_flatMap, List.mem_range, List.mem_replicate] at hs
  obtain ⟨t, ht, -, rfl⟩ := hs
  exact ⟨ht, ht⟩

theorem tgts_append (A B : List (ℕ × ℕ)) : tgts (A ++ B) = tgts A ++ tgts B := by
  simp [tgts, List.flatMap_append]

theorem tgts_replicate (k t : ℕ) : tgts (List.replicate k (t, t)) = List.replicate (2 * k) t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.replicate_succ,
      List.replicate_succ, tgts, List.flatMap_cons, ← tgts, ih]
    rfl

/-- The joins of target `t` give it two incoming edges each. -/
theorem deg_joins : ∀ {w t : ℕ}, t < w → deg (split cur w).2 t = 2 * nJoins cur t
  | 0, _, ht => by omega
  | w + 1, t, ht => by
    rw [deg, joins_succ, tgts_append, List.count_append, tgts_replicate, List.count_replicate]
    rcases Nat.lt_or_ge t w with h | h
    · rw [← deg, deg_joins h]
      simp [show w ≠ t by omega]
    · obtain rfl : t = w := by omega
      have : deg (split cur t).2 t = 0 := by
        rw [deg, List.count_eq_zero]
        intro hm
        simp only [tgts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
        obtain ⟨s, hs, h2⟩ := hm
        have := joins_lt cur t hs
        omega
      rw [← deg, this]
      simp

/-- **The joins have fewer incoming edges per target**, when some target had more than four. -/
theorem maxDeg_joins_lt (hD : 4 < maxDeg cur w) : maxDeg (split cur w).2 w < maxDeg cur w := by
  have : maxDeg (split cur w).2 w ≤ 2 * ((maxDeg cur w + 3) / 4) := by
    refine maxDeg_le _ fun t ht => ?_
    rw [deg_joins cur ht, nJoins]
    have := deg_le_maxDeg cur ht
    omega
  omega

/-- **A node of the split level, on bit `b`, reaches a join that sends both bits to where node `i`
of the original level went on bit `b`.** -/
theorem split_step (hT : ∀ x ∈ tgts cur, x < w) {i : ℕ} (hi : i < cur.length) (b : Bool) :
    (split cur w).2.getD
        (if b then ((split cur w).1.getD i (0, 0)).2 else ((split cur w).1.getD i (0, 0)).1)
        (0, 0) =
      ((if b then (cur.getD i (0, 0)).2 else (cur.getD i (0, 0)).1),
        (if b then (cur.getD i (0, 0)).2 else (cur.getD i (0, 0)).1)) := by
  have hj : (2 * i + if b then 0 else 1) < (tgts cur).length := by
    rw [tgts_length]; cases b <;> simp <;> omega
  have hsplit : (if b then ((split cur w).1.getD i (0, 0)).2
      else ((split cur w).1.getD i (0, 0)).1) = joinOf cur (2 * i + if b then 0 else 1) := by
    simp only [split]
    rw [getD_map_range, ite_pos' hi]
    cases b <;> rfl
  rw [hsplit]
  have ht := tgts_getD_node cur hi b
  have hb := joinOf_bounds cur hj
  have hlt : (tgts cur).getD (2 * i + if b then 0 else 1) 0 < w :=
    hT _ (getD_mem' hj 0)
  rw [joinOf, ← ht]
  exact joins_getD cur hlt (by rw [joinOf] at hb; omega)

end Split

/-! ## The chain of splits -/

/-- One step through a level, on the given bit. -/
def stepLv (lv : List (ℕ × ℕ)) (b : Bool) (i : ℕ) : ℕ :=
  if b then (lv.getD i (0, 0)).2 else (lv.getD i (0, 0)).1

/-- A walk through a list of levels, with a bit for every level and node. -/
def walkLv : List (List (ℕ × ℕ)) → (ℕ → ℕ → Bool) → ℕ → ℕ
  | [], _, i => i
  | lv :: lvs, bits, i => walkLv lvs (fun m => bits (m + 1)) (stepLv lv (bits 0 i) i)

/-- The width after level `m` of a list of levels ending in width `w`. -/
def nextW (P : List (List (ℕ × ℕ))) (w m : ℕ) : ℕ :=
  if m + 1 < P.length then (P.getD (m + 1) []).length else w

theorem split_fst_length (cur : List (ℕ × ℕ)) (w : ℕ) : (split cur w).1.length = cur.length := by
  simp [split]

theorem split_tgts_lt (cur : List (ℕ × ℕ)) (w : ℕ) (hT : ∀ x ∈ tgts cur, x < w) :
    ∀ x ∈ tgts (split cur w).1, x < (split cur w).2.length := by
  intro x hx
  rw [tgts_split, List.mem_map] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  rw [List.mem_range] at hj
  have hb := joinOf_bounds cur hj
  have hlt := hT _ (getD_mem' hj 0)
  have := off_sep cur hlt
  rw [joins_length]
  omega

/-- **The chain of splits is well formed**: its first level has the original width, and each
level's successors exist and have at most four incoming edges. -/
theorem joinParts_ok (w : ℕ) : ∀ (f : ℕ) (cur : List (ℕ × ℕ)), (∀ x ∈ tgts cur, x < w) →
    maxDeg cur w ≤ f + 4 →
    joinParts w f cur ≠ [] ∧ ((joinParts w f cur).getD 0 []).length = cur.length ∧
      ∀ m < (joinParts w f cur).length,
        (∀ x ∈ tgts ((joinParts w f cur).getD m []), x < nextW (joinParts w f cur) w m) ∧
        ∀ x < nextW (joinParts w f cur) w m, deg ((joinParts w f cur).getD m []) x ≤ 4
  | 0, cur, hT, hD => by
    refine ⟨by simp [joinParts], rfl, fun m hm => ?_⟩
    simp only [joinParts, List.length_singleton] at hm
    obtain rfl : m = 0 := by omega
    simp only [joinParts, nextW, List.length_singleton, lt_irrefl, ↓reduceIte]
    exact ⟨hT, fun x hx => le_trans (deg_le_maxDeg cur hx) (by omega)⟩
  | f + 1, cur, hT, hD => by
    by_cases h4 : maxDeg cur w ≤ 4
    · simp only [joinParts, h4, ↓reduceIte]
      refine ⟨by simp, rfl, fun m hm => ?_⟩
      simp only [List.length_singleton] at hm
      obtain rfl : m = 0 := by omega
      simp only [nextW, List.length_singleton, lt_irrefl, ↓reduceIte]
      exact ⟨hT, fun x hx => le_trans (deg_le_maxDeg cur hx) h4⟩
    · simp only [joinParts, h4, ↓reduceIte]
      have hlt := maxDeg_joins_lt cur w (by omega)
      obtain ⟨hne, h0, hall⟩ := joinParts_ok w f (split cur w).2
        (fun x hx => by
          simp only [tgts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
          obtain ⟨s, hs, hx⟩ := hx
          have := joins_lt cur w hs
          rcases hx with rfl | rfl <;> omega)
        (by omega)
      refine ⟨by simp, by simp [split_fst_length], fun m hm => ?_⟩
      rcases m with _ | m
      · have hpos : 0 < (joinParts w f (split cur w).2).length := List.length_pos_iff.2 hne
        simp only [nextW, List.length_cons, List.getD_cons_zero, List.getD_cons_succ,
          show 0 + 1 < (joinParts w f (split cur w).2).length + 1 by omega, ↓reduceIte, h0]
        exact ⟨split_tgts_lt cur w hT, fun x _ => deg_split_le cur w x⟩
      · simp only [List.length_cons] at hm
        have := hall m (by omega)
        simpa [nextW] using this

/-- **The chain of splits computes the same**: from node `i`, whatever the bits at the joins, the
walk ends where node `i` went on its own bit. -/
theorem joinParts_walk (w : ℕ) : ∀ (f : ℕ) (cur : List (ℕ × ℕ)), (∀ x ∈ tgts cur, x < w) →
    ∀ i < cur.length, ∀ bits : ℕ → ℕ → Bool,
      walkLv (joinParts w f cur) bits i = stepLv cur (bits 0 i) i
  | 0, cur, _, i, _, bits => rfl
  | f + 1, cur, hT, i, hi, bits => by
    by_cases h4 : maxDeg cur w ≤ 4
    · simp only [joinParts, h4, ↓reduceIte]; rfl
    · simp only [joinParts, h4, ↓reduceIte, walkLv]
      have hT' : ∀ x ∈ tgts (split cur w).2, x < w := fun x hx => by
        simp only [tgts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
        obtain ⟨s, hs, hx⟩ := hx
        have := joins_lt cur w hs
        rcases hx with rfl | rfl <;> omega
      have hn : stepLv (split cur w).1 (bits 0 i) i < (split cur w).2.length := by
        have hi' : i < (split cur w).1.length := by rw [split_fst_length]; exact hi
        have hmem : stepLv (split cur w).1 (bits 0 i) i ∈ tgts (split cur w).1 := by
          have h1 : (split cur w).1.getD i (0, 0) ∈ (split cur w).1 := getD_mem' hi' _
          simp only [stepLv, tgts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨_, h1, by cases bits 0 i <;> simp⟩
        exact split_tgts_lt cur w hT _ hmem
      rw [joinParts_walk w f _ hT' _ hn]
      have hs := split_step cur w hT hi (bits 0 i)
      simp only [stepLv] at hs ⊢
      rw [hs]
      split_ifs <;> rfl

/-! ## Concatenated levels -/

/-- Where part `k` begins in the concatenation. -/
def pos {α : Type} (Ps : List (List α)) (k : ℕ) : ℕ := ((Ps.take k).map List.length).sum

theorem pos_succ {α : Type} : ∀ (Ps : List (List α)) (k : ℕ), k < Ps.length →
    pos Ps (k + 1) = pos Ps k + (Ps.getD k []).length
  | [], _, h => by simp at h
  | P :: Ps, 0, _ => by simp [pos]
  | P :: Ps, k + 1, h => by
    have := pos_succ Ps k (by simpa using h)
    simp only [pos, List.take_succ_cons, List.map_cons, List.sum_cons] at this ⊢
    simp only [List.getD_cons_succ]
    omega

theorem flat_length {α : Type} (Ps : List (List α)) :
    (Ps.flatMap id).length = pos Ps Ps.length := by
  simp [pos]

theorem flat_getD {α : Type} : ∀ (Ps : List (List α)) (k m : ℕ) (d : α), k < Ps.length →
    m < (Ps.getD k []).length → (Ps.flatMap id).getD (pos Ps k + m) d = (Ps.getD k []).getD m d
  | [], _, _, _, h, _ => by simp at h
  | P :: Ps, 0, m, d, _, hm => by
    simp only [List.getD_cons_zero] at hm ⊢
    simp only [pos, List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatMap_cons, id]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm, ← List.getD_eq_getElem?_getD]
  | P :: Ps, k + 1, m, d, hk, hm => by
    simp only [List.getD_cons_succ] at hm ⊢
    have ih := flat_getD Ps k m d (by simpa using hk) hm
    simp only [pos, List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons, id]
      at ih ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show P.length + ((List.take k Ps).map List.length).sum + m - P.length =
        ((List.take k Ps).map List.length).sum + m by omega, ← List.getD_eq_getElem?_getD]
    exact ih

theorem flat_decompose {α : Type} : ∀ (Ps : List (List α)) (n : ℕ), n < (Ps.flatMap id).length →
    ∃ k < Ps.length, ∃ m < (Ps.getD k []).length, n = pos Ps k + m
  | [], n, h => by simp at h
  | P :: Ps, n, h => by
    simp only [List.flatMap_cons, id, List.length_append] at h
    rcases Nat.lt_or_ge n P.length with hn | hn
    · exact ⟨0, by simp, n, by simpa using hn, by simp [pos]⟩
    · obtain ⟨k, hk, m, hm, he⟩ := flat_decompose Ps (n - P.length) (by omega)
      refine ⟨k + 1, by simpa using hk, m, by simpa using hm, ?_⟩
      simp only [pos, List.take_succ_cons, List.map_cons, List.sum_cons] at he ⊢
      omega

theorem pos_congr {α β : Type} : ∀ (Ps : List (List α)) (Qs : List (List β)),
    Ps.length = Qs.length → (∀ k < Ps.length, (Ps.getD k []).length = (Qs.getD k []).length) →
    ∀ k, pos Ps k = pos Qs k
  | [], [], _, _, k => by simp [pos]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | P :: Ps, Q :: Qs, h, hl, k => by
    rcases k with _ | k
    · rfl
    · have := pos_congr Ps Qs (by simpa using h)
        (fun k hk => by simpa using hl (k + 1) (by simpa using hk)) k
      have h0 := hl 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      simp only [pos, List.take_succ_cons, List.map_cons, List.sum_cons] at this ⊢
      omega

/-! ## Walking a program -/

theorem evalFrom_add (q : Program) (xs : List Bool) : ∀ (m n a i : ℕ),
    q.evalFrom xs (m + n) a i = q.evalFrom xs n (a + m) (q.evalFrom xs m a i)
  | 0, n, a, i => by simp; rfl
  | m + 1, n, a, i => by
    rw [show m + 1 + n = (m + n) + 1 by omega, evalFrom_succ, evalFrom_succ,
      evalFrom_add q xs m n, show a + 1 + m = a + (m + 1) by omega]

theorem evalFrom_walk (q : Program) (xs : List Bool) : ∀ (lvs : List (List (ℕ × ℕ))) (a i : ℕ),
    (∀ m < lvs.length, q.levels.getD (a + m) [] = lvs.getD m []) →
    q.evalFrom xs lvs.length a i = walkLv lvs (fun m n => q.bitAt xs (a + m) n) i
  | [], _, _, _ => rfl
  | lv :: lvs, a, i, h => by
    rw [List.length_cons, evalFrom_succ, walkLv]
    have h0 := h 0 (by simp)
    simp only [add_zero, List.getD_cons_zero] at h0
    rw [evalFrom_walk q xs lvs (a + 1) _ (fun m hm => by
      have := h (m + 1) (by simpa using hm)
      rwa [show a + (m + 1) = a + 1 + m by omega, List.getD_cons_succ] at this)]
    simp only [stepLv, h0, add_zero]
    congr 1
    funext m n
    rw [show a + 1 + m = a + (m + 1) by omega]

theorem pos_mono {α : Type} (Ps : List (List α)) : ∀ {k k' : ℕ}, k ≤ k' → k' ≤ Ps.length →
    pos Ps k ≤ pos Ps k'
  | k, 0, h, _ => by rw [show k = 0 by omega]
  | k, k' + 1, h, h' => by
    rcases Nat.lt_or_ge k (k' + 1) with hk | hk
    · have := pos_mono Ps (show k ≤ k' by omega) (by omega)
      rw [pos_succ Ps k' (by omega)]; omega
    · rw [show k = k' + 1 by omega]

/-! ## The program with join trees -/

section Tree

variable (p : Program)

/-- The parts, as a list. -/
def partsList : List (List (List (ℕ × ℕ))) := (List.range p.levels.length).map p.partsOf

theorem partsList_length : (partsList p).length = p.levels.length := by simp [partsList]

theorem partsList_getD {k : ℕ} (hk : k < p.levels.length) :
    (partsList p).getD k [] = p.partsOf k := by
  rw [partsList, getD_map_range, ite_pos' hk]

theorem joinTree_levels : (joinTree p).levels = (partsList p).flatMap id := rfl

theorem width_eq (q : Program) (n : ℕ) :
    q.width n = if n < q.levels.length then (q.levels.getD n []).length else q.sinks := rfl

variable (hr : ∀ l < p.levels.length, ∀ x ∈ tgts (p.levels.getD l []), x < p.width (l + 1))
include hr

theorem partsOf_ok {k : ℕ} (hk : k < p.levels.length) :
    p.partsOf k ≠ [] ∧ ((p.partsOf k).getD 0 []).length = p.width k ∧
      ∀ m < (p.partsOf k).length,
        (∀ x ∈ tgts ((p.partsOf k).getD m []), x < nextW (p.partsOf k) (p.width (k + 1)) m) ∧
        ∀ x < nextW (p.partsOf k) (p.width (k + 1)) m, deg ((p.partsOf k).getD m []) x ≤ 4 := by
  obtain ⟨h1, h2, h3⟩ := joinParts_ok (p.width (k + 1))
    (maxDeg (p.levels.getD k []) (p.width (k + 1))) (p.levels.getD k []) (hr k hk) (by omega)
  refine ⟨h1, ?_, h3⟩
  rw [partsOf, h2]
  simp [width, hk]

omit hr in
theorem jt_level {k m : ℕ} (hk : k < p.levels.length) (hm : m < (p.partsOf k).length) :
    (joinTree p).levels.getD (pos (partsList p) k + m) [] = (p.partsOf k).getD m [] := by
  rw [joinTree_levels, flat_getD _ _ _ _ (by rwa [partsList_length])
    (by rwa [partsList_getD p hk]), partsList_getD p hk]

omit hr in
theorem jt_length : (joinTree p).levels.length = pos (partsList p) p.levels.length := by
  rw [joinTree_levels, flat_length, partsList_length]

omit hr in
theorem jt_width {k m : ℕ} (hk : k < p.levels.length) (hm : m < (p.partsOf k).length) :
    (joinTree p).width (pos (partsList p) k + m) = ((p.partsOf k).getD m []).length := by
  have hs := pos_succ (partsList p) k (by rwa [partsList_length])
  have hle := pos_mono (partsList p) (show k + 1 ≤ p.levels.length by omega)
    (by rw [partsList_length])
  rw [partsList_getD p hk] at hs
  rw [width_eq, ite_pos' (by rw [jt_length p]; omega), jt_level p hk hm]

theorem jt_width_pos {k : ℕ} (hk : k ≤ p.levels.length) :
    (joinTree p).width (pos (partsList p) k) = p.width k := by
  rcases Nat.lt_or_ge k p.levels.length with h | h
  · have := (p.partsOf_ok hr h)
    have hpos : 0 < (p.partsOf k).length := List.length_pos_iff.2 this.1
    rw [show pos (partsList p) k = pos (partsList p) k + 0 by rfl, jt_width p h hpos, this.2.1]
  · obtain rfl : k = p.levels.length := by omega
    rw [width_eq, ite_neg' (by rw [jt_length p]; omega)]
    simp [width]
    rfl

theorem jt_next {k m : ℕ} (hk : k < p.levels.length) (hm : m < (p.partsOf k).length) :
    (joinTree p).width (pos (partsList p) k + m + 1) = nextW (p.partsOf k) (p.width (k + 1)) m := by
  unfold nextW
  split_ifs with h
  · exact jt_width p hk h
  · have hs := pos_succ (partsList p) k (by rwa [partsList_length])
    rw [partsList_getD p hk] at hs
    rw [show pos (partsList p) k + m + 1 = pos (partsList p) (k + 1) by omega]
    exact jt_width_pos p hr (by omega)

/-- **The program with join trees is well formed.** -/
theorem joinTree_wellFormed (h0 : 0 < p.width 0) : (joinTree p).wellFormed = true := by
  refine wellFormed_of _ ?_ (fun n hn s hs => ?_) (fun n hn t ht => ?_)
  · rw [show (0 : ℕ) = pos (partsList p) 0 from rfl, jt_width_pos p hr (Nat.zero_le _)]
    exact h0
  · rw [joinTree_levels] at hn
    obtain ⟨k, hk, m, hm, rfl⟩ := flat_decompose _ n hn
    rw [partsList_length] at hk
    rw [partsList_getD p hk] at hm
    rw [jt_level p hk hm] at hs
    rw [jt_next p hr hk hm]
    have := ((p.partsOf_ok hr hk).2.2 m hm).1
    exact ⟨this _ (by simp only [tgts, List.mem_flatMap]; exact ⟨s, hs, by simp⟩),
      this _ (by simp only [tgts, List.mem_flatMap]; exact ⟨s, hs, by simp⟩)⟩
  · rw [joinTree_levels] at hn
    obtain ⟨k, hk, m, hm, rfl⟩ := flat_decompose _ n hn
    rw [partsList_length] at hk
    rw [partsList_getD p hk] at hm
    rw [jt_level p hk hm]
    rw [jt_next p hr hk hm] at ht
    exact ((p.partsOf_ok hr hk).2.2 m hm).2 t ht

/-- The variables, as a list of parts. -/
def varsList : List (List (List ℕ)) :=
  (List.range p.levels.length).map fun l =>
    ((List.range (p.width l)).map (p.varOf l)) ::
      ((p.partsOf l).drop 1).map fun lv => lv.map fun _ => 0

omit hr in
theorem joinTree_vars : (joinTree p).vars = (varsList p).flatMap id := rfl

/-- Every original node keeps its variable. -/
theorem jt_bitAt (xs : List Bool) {k i : ℕ} (hk : k < p.levels.length) (hi : i < p.width k) :
    (joinTree p).bitAt xs (pos (partsList p) k) i = p.bitAt xs k i := by
  have hne := (p.partsOf_ok hr hk).1
  have hV : ∀ k < p.levels.length, (varsList p).getD k [] =
      ((List.range (p.width k)).map (p.varOf k)) ::
        ((p.partsOf k).drop 1).map fun lv => lv.map fun _ => 0 := fun k hk => by
    rw [varsList, getD_map_range, ite_pos' hk]
  have hpos : pos (partsList p) k = pos (varsList p) k := by
    refine pos_congr _ _ (by simp [partsList, varsList]) (fun k' hk' => ?_) k
    rw [partsList_length] at hk'
    rw [partsList_getD p hk', hV k' hk']
    have := (p.partsOf_ok hr hk').1
    simp only [List.length_cons, List.length_map, List.length_drop]
    have : 0 < (p.partsOf k').length := List.length_pos_iff.2 this
    omega
  simp only [bitAt, varOf]
  rw [joinTree_vars, hpos, show pos (varsList p) k = pos (varsList p) k + 0 by rfl,
    flat_getD _ _ _ _ (by simpa [varsList] using hk) (by rw [hV k hk]; simp), hV k hk,
    List.getD_cons_zero, getD_map_range, ite_pos' hi]
  rfl

/-- **The program with join trees computes the same.** -/
theorem joinTree_eval (h0 : 0 < p.width 0) (xs : List Bool) :
    (joinTree p).eval xs = p.eval xs := by
  have key : ∀ k ≤ p.levels.length,
      (joinTree p).evalFrom xs (pos (partsList p) k) 0 0 = p.evalFrom xs k 0 0 ∧
        p.evalFrom xs k 0 0 < p.width k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, h0⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hk' : k < p.levels.length := by omega
      have hs := pos_succ (partsList p) k (by rwa [partsList_length])
      rw [partsList_getD p hk'] at hs
      have hw : p.width k = (p.levels.getD k []).length := by simp [width, hk']
      -- through the parts of level k
      have hwalk := evalFrom_walk (joinTree p) xs (p.partsOf k) (pos (partsList p) k)
        (p.evalFrom xs k 0 0) (fun m hm => jt_level p hk' hm)
      have hj : walkLv (p.partsOf k) (fun m n => (joinTree p).bitAt xs (pos (partsList p) k + m) n)
          (p.evalFrom xs k 0 0) = stepLv (p.levels.getD k [])
            ((joinTree p).bitAt xs (pos (partsList p) k + 0) (p.evalFrom xs k 0 0))
            (p.evalFrom xs k 0 0) :=
        joinParts_walk _ _ _ (hr k hk') _ (by omega) _
      rw [hj] at hwalk
      have hb := jt_bitAt p hr xs hk' ih2
      simp only [add_zero] at hwalk
      rw [hb] at hwalk
      have hp : p.evalFrom xs (k + 1) 0 0 =
          stepLv (p.levels.getD k []) (p.bitAt xs k (p.evalFrom xs k 0 0))
            (p.evalFrom xs k 0 0) := by
        rw [evalFrom_add p xs k 1 0 0, zero_add, evalFrom_succ]
        rfl
      refine ⟨?_, ?_⟩
      · rw [hs, evalFrom_add, zero_add, ih1, hwalk, hp]
      · rw [hp]
        apply hr k hk'
        have hmem : (p.levels.getD k []).getD (p.evalFrom xs k 0 0) (0, 0) ∈ p.levels.getD k [] :=
          getD_mem' (by omega) _
        simp only [stepLv, tgts, List.mem_flatMap]
        exact ⟨_, hmem, by split_ifs <;> simp⟩
  have := (key p.levels.length le_rfl).1
  rw [← jt_length p] at this
  exact this

end Tree

/-- **The ant runs every program, of any in-degree**: compiled with join trees, the layout of a
program whose successors exist sends the ant, for every input, to the head of the sink the
program computes, on that head's whole road. -/
theorem reads_joinTree (p : Program) (h0 : 0 < p.width 0)
    (hr : ∀ l < p.levels.length, ∀ x ∈ tgts (p.levels.getD l []), x < p.width (l + 1))
    (xs : List Bool) :
    Known (onRoad (sinkHead ((joinTree p).frame (joinTree p).levels.length (p.eval xs))))
      (seed.move (sinkHead ((joinTree p).frame (joinTree p).levels.length (p.eval xs))))
      (run (routeTime ((joinTree p).route xs)) ((joinTree p).start xs)) := by
  have h := reads_wf (joinTree p) (joinTree_wellFormed p hr h0) xs
  rwa [outHead, joinTree_eval p hr h0] at h

end Program

end Ant
