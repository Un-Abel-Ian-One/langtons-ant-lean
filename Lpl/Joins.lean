import Lpl.Program

/-!
# In-degree above 4: join levels

A node's conveyor has four merge roads (0, 16, 32, 52), so a node takes at most four incoming
edges. **`withJoins`** inserts **join levels** where a node of the next level has more: a join is an
ordinary node whose two edges go to the same node (its bit does not matter); it takes up to four
incoming edges and sends two on, so every join level halves the in-degree. Joins are nodes, so
the layout, the catalogue and its theorems apply to the new program unchanged.

What the new program computes is that of the old one: a level whose nodes send both bits to the
same node is a **pass level**, and **`dropLevel_eval`** says that deleting a pass level (composing
the level before with it) changes nothing; **`eval_congr`**: programs with the same levels and the
same variables on their nodes compute the same. `dropAll` deletes a list of pass levels,
checking each, so an instance needs only these structural checks, not one check per input.
-/

namespace Ant

namespace Program

/-! ## Joins -/

/-- A list in groups of four. -/
def chunks4 {α : Type} (l : List α) : List (List α) :=
  (List.range ((l.length + 3) / 4)).map fun k => (l.drop (4 * k)).take 4

/-- The edges of a level into node `t` of the next level, in order (node by node, bit 1 then
bit 0). -/
def insOf (cur : List (ℕ × ℕ)) (t : ℕ) : List (ℕ × Bool) :=
  ((cur.zipIdx.flatMap fun ⟨s, i⟩ => [(i, true, s.2), (i, false, s.1)]).filter
    fun e => e.2.2 == t).map fun e => (e.1, e.2.1)

/-- The largest in-degree of the next level (of width `w`). -/
def maxIn (cur : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  ((List.range w).map fun t => (insOf cur t).length).foldl max 0

/-- One join level: the level redirected to the joins, and the joins (each sends both bits to its
target). Each target's incoming edges are taken four at a time. -/
def joinStep (cur : List (ℕ × ℕ)) (w : ℕ) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  let groups := (List.range w).flatMap fun t => (chunks4 (insOf cur t)).map fun g => (t, g)
  let idx := fun (e : ℕ × Bool) => (groups.findIdx? fun g => g.2.contains e).getD 0
  (cur.zipIdx.map fun ⟨_, i⟩ => (idx (i, false), idx (i, true)), groups.map fun g => (g.1, g.1))

/-- A level and the join levels after it (`fuel` bounds their number). -/
def joinLevels (cur : List (ℕ × ℕ)) (vs : List ℕ) (w : ℕ) :
    ℕ → List (List (ℕ × ℕ)) × List (List ℕ)
  | 0 => ([cur], [vs])
  | f + 1 =>
    if maxIn cur w ≤ 4 then ([cur], [vs])
    else
      let st := joinStep cur w
      let r := joinLevels st.2 (List.replicate st.2.length 0) w f
      (st.1 :: r.1, vs :: r.2)

/-- **Insert join levels** wherever a node has more than four incoming edges. Variables become
explicit. -/
def withJoins (p : Program) : Program :=
  let parts := (List.range p.levels.length).map fun l =>
    joinLevels (p.levels.getD l []) ((List.range (p.width l)).map (p.varOf l)) (p.width (l + 1)) 64
  { levels := parts.flatMap (·.1), sinks := p.sinks, vars := parts.flatMap (·.2) }

/-! ## Deleting pass levels -/

/-- Successors exist, and level 0 has a node. -/
def inRange (p : Program) : Bool :=
  decide (0 < p.width 0) &&
    (List.range p.levels.length).all fun l => (p.levels.getD l []).all fun s =>
      decide (s.1 < p.width (l + 1)) && decide (s.2 < p.width (l + 1))

/-- Level `l` is a pass level: every node sends both bits to the same node. -/
def isPass (p : Program) (l : ℕ) : Bool := (p.levels.getD l []).all fun s => s.1 == s.2

/-- Delete level `l` (`1 ≤ l`): level `l - 1` goes straight to where level `l` sends it; variables
become explicit. -/
def dropLevel (q : Program) (l : ℕ) : Program :=
  let pass := q.levels.getD l []
  let prev := (q.levels.getD (l - 1) []).map fun s =>
    ((pass.getD s.1 (0, 0)).1, (pass.getD s.2 (0, 0)).1)
  let sh := fun l' => if l' < l then l' else l' + 1
  let lv := (List.range (q.levels.length - 1)).map fun l' =>
    if l' = l - 1 then prev else q.levels.getD (sh l') []
  { levels := lv, sinks := q.sinks,
    vars := (List.range (q.levels.length - 1)).map fun l' =>
      (List.range (lv.getD l' []).length).map (q.varOf (sh l')) }

theorem getD_map_range {α : Type} (n : ℕ) (f : ℕ → α) (k : ℕ) (d : α) :
    ((List.range n).map f).getD k d = if k < n then f k else d := by
  by_cases h : k < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem getD_nil_of_le {α : Type} {l : List α} {k : ℕ} (h : l.length ≤ k) (d : α) :
    l.getD k d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_mem' {α : Type} {l : List α} {k : ℕ} (h : k < l.length) (d : α) : l.getD k d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem getD_map_lt {α β : Type} {l : List α} {k : ℕ} (h : k < l.length) (f : α → β) (d : β)
    (d' : α) : (l.map f).getD k d = f (l.getD k d') := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem ite_pos' {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Unfolding one level of `evalFrom`. -/
theorem evalFrom_succ (p : Program) (xs : List Bool) (m l i : ℕ) :
    p.evalFrom xs (m + 1) l i = p.evalFrom xs m (l + 1)
      (if p.bitAt xs l i then ((p.levels.getD l []).getD i (0, 0)).2
        else ((p.levels.getD l []).getD i (0, 0)).1) := rfl

/-- Where a node's two successors agree, its bit does not matter. -/
theorem evalFrom_pass (p : Program) (xs : List Bool) (m l i : ℕ)
    (h : ((p.levels.getD l []).getD i (0, 0)).1 = ((p.levels.getD l []).getD i (0, 0)).2) :
    p.evalFrom xs (m + 1) l i = p.evalFrom xs m (l + 1) ((p.levels.getD l []).getD i (0, 0)).1 := by
  rw [evalFrom_succ]
  cases p.bitAt xs l i
  · rfl
  · simp only [↓reduceIte]; rw [h]

theorem isPass_getD {q : Program} {l : ℕ} (hp : q.isPass l = true) (j : ℕ) :
    ((q.levels.getD l []).getD j (0, 0)).1 = ((q.levels.getD l []).getD j (0, 0)).2 := by
  by_cases hj : j < (q.levels.getD l []).length
  · have := List.all_eq_true.1 hp _ (getD_mem' hj (0, 0))
    simpa using this
  · rw [getD_nil_of_le (by omega)]

/-- **Deleting a pass level changes nothing.** -/
theorem dropLevel_eval (q : Program) (l : ℕ) (hl1 : 1 ≤ l) (hlL : l < q.levels.length)
    (hp : q.isPass l = true) (hr : q.inRange = true) (xs : List Bool) :
    (q.dropLevel l).eval xs = q.eval xs := by
  set q' := q.dropLevel l with hq'
  have hlen : q'.levels.length = q.levels.length - 1 := by simp [hq', dropLevel]
  -- levels of q' in terms of q
  have hlev : ∀ l', q'.levels.getD l' [] =
      if l' = l - 1 then (q.levels.getD (l - 1) []).map (fun s =>
          (((q.levels.getD l []).getD s.1 (0, 0)).1, ((q.levels.getD l []).getD s.2 (0, 0)).1))
      else q.levels.getD (if l' < l then l' else l' + 1) [] := by
    intro l'
    simp only [hq', dropLevel]
    rw [getD_map_range]
    by_cases h1 : l' < q.levels.length - 1
    · rw [ite_pos' h1]
    · rw [ite_neg' h1]
      split_ifs with h2 h3
      · omega
      · omega
      · exact (getD_nil_of_le (by omega) _).symm
  have hvars : q'.vars = (List.range (q.levels.length - 1)).map fun l' =>
      (List.range (q'.levels.getD l' []).length).map (q.varOf (if l' < l then l' else l' + 1)) :=
    rfl
  have hvar : ∀ l' i, i < (q'.levels.getD l' []).length →
      q'.varOf l' i = q.varOf (if l' < l then l' else l' + 1) i := by
    intro l' i hi
    have hl' : l' < q.levels.length - 1 := by
      by_contra hc
      rw [getD_nil_of_le (by rw [hlen]; omega)] at hi
      simp at hi
    change (q'.vars.getD l' []).getD i l' = _
    rw [hvars, getD_map_range, ite_pos' hl', getD_map_range, ite_pos' hi]
  -- a node out of a level's list has successors (0, 0)
  have hbit : ∀ (r : Program) (l' i : ℕ) (b : Bool), ¬ i < (r.levels.getD l' []).length →
      (if b then ((r.levels.getD l' []).getD i (0, 0)).2
        else ((r.levels.getD l' []).getD i (0, 0)).1) = 0 := by
    intro r l' i b hi
    rw [getD_nil_of_le (by omega)]; cases b <;> rfl
  -- after the deleted level: q' at `l'` is q at `l' + 1`
  have hA : ∀ m l' i, l ≤ l' → q'.evalFrom xs m l' i = q.evalFrom xs m (l' + 1) i := by
    intro m
    induction m with
    | zero => intro l' i _; rfl
    | succ m ih =>
      intro l' i hl'
      rw [evalFrom_succ, evalFrom_succ, ih _ _ (by omega)]
      have e1 : q'.levels.getD l' [] = q.levels.getD (l' + 1) [] := by
        rw [hlev]; rw [ite_neg' (by omega), ite_neg' (by omega)]
      by_cases hi : i < (q'.levels.getD l' []).length
      · have e2 : q'.bitAt xs l' i = q.bitAt xs (l' + 1) i := by
          simp only [bitAt]; rw [hvar l' i hi, ite_neg' (by omega)]
        rw [e1, e2]
      · have hi' : ¬ i < (q.levels.getD (l' + 1) []).length := by rwa [← e1]
        rw [hbit q' l' i _ hi, hbit q (l' + 1) i _ hi']
  -- before: q' takes one level fewer
  have hrange : ∀ l' s, l' < q.levels.length → s ∈ q.levels.getD l' [] →
      s.1 < q.width (l' + 1) ∧ s.2 < q.width (l' + 1) := by
    intro l' s hl' hs
    simp only [inRange, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hr
    exact hr.2 l' hl' s hs
  have hwidth : ∀ l', l' < q.levels.length → q.width l' = (q.levels.getD l' []).length := by
    intro l' h; simp [width, h]
  have hC : ∀ m n l' i, l' + m + 1 = l → i < (q.levels.getD l' []).length →
      q'.evalFrom xs (m + 1 + n) l' i = q.evalFrom xs (m + 2 + n) l' i := by
    intro m n
    induction m with
    | zero =>
      intro l' i hm hi
      have hl' : l' = l - 1 := by omega
      subst hl'
      have hpass := fun j => evalFrom_pass q xs n l j (isPass_getD hp j)
      rw [show 0 + 1 + n = n + 1 by omega, show 0 + 2 + n = n + 1 + 1 by omega,
        evalFrom_succ, evalFrom_succ, show l - 1 + 1 = l by omega, hpass]
      have e1 : q'.levels.getD (l - 1) [] = (q.levels.getD (l - 1) []).map (fun s =>
          (((q.levels.getD l []).getD s.1 (0, 0)).1,
            ((q.levels.getD l []).getD s.2 (0, 0)).1)) := by
        rw [hlev, ite_pos' rfl]
      have hi' : i < (q'.levels.getD (l - 1) []).length := by rw [e1]; simpa using hi
      have e2 : q'.bitAt xs (l - 1) i = q.bitAt xs (l - 1) i := by
        simp only [bitAt]; rw [hvar _ i hi', ite_pos' (by omega)]
      rw [e2, e1, getD_map_lt hi _ _ (0, 0), hA n l _ le_rfl]
      cases q.bitAt xs (l - 1) i <;> rfl
    | succ m ih =>
      intro l' i hm hi
      rw [show m + 1 + 1 + n = (m + 1 + n) + 1 by omega,
        show m + 1 + 2 + n = (m + 2 + n) + 1 by omega, evalFrom_succ, evalFrom_succ]
      have e1 : q'.levels.getD l' [] = q.levels.getD l' [] := by
        rw [hlev, ite_neg' (by omega), ite_pos' (by omega)]
      have hi' : i < (q'.levels.getD l' []).length := by rwa [e1]
      have e2 : q'.bitAt xs l' i = q.bitAt xs l' i := by
        simp only [bitAt]; rw [hvar _ i hi', ite_pos' (by omega)]
      rw [e1, e2]
      have hs := hrange l' _ (by omega) (getD_mem' hi (0, 0))
      rw [hwidth (l' + 1) (by omega)] at hs
      apply ih _ _ (by omega)
      cases q.bitAt xs l' i
      · exact hs.1
      · exact hs.2
  -- the whole run
  have h0 : 0 < (q.levels.getD 0 []).length := by
    have h0w : 0 < q.width 0 := by
      simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.1
    rwa [← hwidth 0 (by omega)]
  have := hC (l - 1) (q.levels.length - 1 - l) 0 0 (by omega) h0
  simp only [eval, hlen]
  rw [show q.levels.length - 1 = l - 1 + 1 + (q.levels.length - 1 - l) by omega, this,
    show l - 1 + 2 + (q.levels.length - 1 - l) = q.levels.length by omega]

/-- Delete a list of pass levels, in order, checking each; `none` if a check fails. -/
def dropAll : Program → List ℕ → Option Program
  | q, [] => some q
  | q, l :: ls =>
    if 1 ≤ l ∧ l < q.levels.length ∧ q.isPass l = true ∧ q.inRange = true then
      dropAll (q.dropLevel l) ls
    else none

theorem dropAll_eval : ∀ (q : Program) (ls : List ℕ) (r : Program), dropAll q ls = some r →
    ∀ xs, r.eval xs = q.eval xs
  | q, [], r, h, xs => by cases h; rfl
  | q, l :: ls, r, h, xs => by
    simp only [dropAll] at h
    split_ifs at h with hc
    rw [dropAll_eval _ ls r h xs, dropLevel_eval q l hc.1 hc.2.1 hc.2.2.1 hc.2.2.2]

/-! ## Same programs -/

/-- Same levels and sinks, and the same variable at every node. -/
def sameAs (r p : Program) : Bool :=
  decide (r.levels = p.levels) && decide (r.sinks = p.sinks) &&
    (List.range p.levels.length).all fun l =>
      (List.range (p.levels.getD l []).length).all fun i => r.varOf l i == p.varOf l i

/-- **Programs with the same levels and variables compute the same.** -/
theorem eval_congr (r p : Program) (h : r.sameAs p = true) (xs : List Bool) :
    r.eval xs = p.eval xs := by
  simp only [sameAs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨hlv, -⟩, hv⟩ := h
  have key : ∀ m l i, r.evalFrom xs m l i = p.evalFrom xs m l i := by
    intro m
    induction m with
    | zero => intro l i; rfl
    | succ m ih =>
      intro l i
      rw [evalFrom_succ, evalFrom_succ, ih, hlv]
      by_cases hl : l < p.levels.length
      · by_cases hi : i < (p.levels.getD l []).length
        · have e : r.bitAt xs l i = p.bitAt xs l i := by simp only [bitAt, hv l hl i hi]
          simp only [e]
        · have e : (p.levels.getD l []).getD i (0, 0) = (0, 0) := getD_nil_of_le (by omega) _
          rw [e]; cases r.bitAt xs l i <;> cases p.bitAt xs l i <;> rfl
      · have e : p.levels.getD l [] = [] := getD_nil_of_le (by omega) _
        rw [e]; cases r.bitAt xs l i <;> cases p.bitAt xs l i <;> rfl
  simp only [eval, key, hlv]

end Program

end Ant
