import Lpl.SpacingProof

/-!
# The spacing proof, part 2: separation

The main induction tracks the **external cells**: black cells outside the current subtree.
`ExtOK` says each one is safe for every box any path inside the subtree can produce. It is
(a) off the subtree's entry-leg band, or behind the leg's start, and (b) clear of the band
every inner leg can occupy, for each tick the subtree owns.
-/

namespace Ant

/-! ## Black cells of a list of tree cells -/

/-- The black cells (true literals) among a list of tree cells. -/
def blackOf (L : List (Pos × ℕ × Bool)) (x : ℕ → Bool) : Finset Pos :=
  ((L.filter (fun c => x c.2.1 == c.2.2)).map Prod.fst).toFinset

theorem mem_blackOf {L : List (Pos × ℕ × Bool)} {x : ℕ → Bool} {o : Pos} :
    o ∈ blackOf L x ↔ ∃ c ∈ L, x c.2.1 = c.2.2 ∧ c.1 = o := by
  simp [blackOf, List.mem_filter, and_assoc]

theorem blackOf_cells {L : List (Pos × ℕ × Bool)} {x : ℕ → Bool} {o : Pos}
    (h : o ∈ blackOf L x) : o ∈ L.map Prod.fst := by
  obtain ⟨c, hc, -, rfl⟩ := mem_blackOf.1 h
  exact List.mem_map_of_mem hc

theorem blackOf_append (L₁ L₂ : List (Pos × ℕ × Bool)) (x : ℕ → Bool) :
    blackOf (L₁ ++ L₂) x = blackOf L₁ x ∪ blackOf L₂ x := by
  ext o; simp only [mem_blackOf, List.mem_append, Finset.mem_union]
  constructor
  · rintro ⟨c, hc | hc, h⟩
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, Or.inl hc, h⟩
    · exact ⟨c, Or.inr hc, h⟩

theorem blackOf_cons (a : Pos × ℕ × Bool) (L : List (Pos × ℕ × Bool)) (x : ℕ → Bool) :
    blackOf (a :: L) x = (if x a.2.1 = a.2.2 then {a.1} else ∅) ∪ blackOf L x := by
  ext o; simp only [mem_blackOf, List.mem_cons, Finset.mem_union]
  split_ifs with h
  · simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨c, rfl | hc, h1, h2⟩
      · exact Or.inl h2.symm
      · exact Or.inr ⟨c, hc, h1, h2⟩
    · rintro (rfl | ⟨c, hc, h1, h2⟩)
      · exact ⟨a, Or.inl rfl, h, rfl⟩
      · exact ⟨c, Or.inr hc, h1, h2⟩
  · simp only [Finset.notMem_empty, false_or]
    constructor
    · rintro ⟨c, rfl | hc, h1, h2⟩
      · exact absurd h1 h
      · exact ⟨c, hc, h1, h2⟩
    · rintro ⟨c, hc, h1, h2⟩
      exact ⟨c, Or.inr hc, h1, h2⟩

/-! ## External cells -/

/-- **External cells are safe** for the subtree at head `(sw, p)` with ticks `[ta, ta')` and
`[tb, tb')`. -/
def ExtOK (sw : Bool) (p : Pos) (ta tb ta' tb' : ℕ) (E : Finset Pos) : Prop :=
  ∀ e ∈ E,
    (if sw then bC e < bC p - 18 ∨ bC p + 38 < bC e ∨ aC e < aC p
     else aC e < aC p - 106 ∨ aC p + 46 < aC e ∨ bC e < bC p) ∧
    (∀ t : ℕ, ta ≤ t → t < ta' → aC e < t * gap + 60 ∨ t * gap + 219 < aC e) ∧
    (∀ t : ℕ, tb ≤ t → t < tb' → bC e < t * gap + 104 ∨ t * gap + 167 < bC e)

theorem ExtOK.union {sw : Bool} {p : Pos} {ta tb ta' tb' : ℕ} {E F : Finset Pos}
    (hE : ExtOK sw p ta tb ta' tb' E) (hF : ExtOK sw p ta tb ta' tb' F) :
    ExtOK sw p ta tb ta' tb' (E ∪ F) := fun e he =>
  (Finset.mem_union.1 he).elim (hE e) (hF e)

theorem ExtOK.narrow {sw : Bool} {p : Pos} {ta tb ta' tb' ta₂ tb₂ ta₂' tb₂' : ℕ}
    {E : Finset Pos} (h : ExtOK sw p ta tb ta' tb' E) (h1 : ta ≤ ta₂) (h2 : tb ≤ tb₂)
    (h3 : ta₂' ≤ ta') (h4 : tb₂' ≤ tb') : ExtOK sw p ta₂ tb₂ ta₂' tb₂' E := by
  intro e he
  obtain ⟨ha, hb, hc⟩ := h e he
  exact ⟨ha, fun t ht1 ht2 => hb t (by omega) (by omega),
    fun t ht1 ht2 => hc t (by omega) (by omega)⟩

/-- External cells are off the final ray of the entry leg. -/
theorem ExtOK.final {sw : Bool} {p : Pos} {ta tb ta' tb' : ℕ} {E : Finset Pos}
    (h : ExtOK sw p ta tb ta' tb' E) : ∀ e ∈ E, finalOut sw p e := by
  intro e he
  have ha := (h e he).1
  cases sw <;> simp only [finalOut, Bool.false_eq_true, ite_false, ite_true] at ha ⊢ <;> omega

/-- External cells are off the straight road of the entry leg. -/
theorem ExtOK.straight {sw : Bool} {p : Pos} {ta tb ta' tb' : ℕ} {E : Finset Pos}
    (h : ExtOK sw p ta tb ta' tb' E) (D : ℕ) : ∀ e ∈ E, straightOut sw p D e := by
  intro e he
  have ha := (h e he).1
  cases sw <;> simp only [straightOut, boxOut, Bool.false_eq_true, ite_false, ite_true] at ha ⊢
    <;> omega

/-- External cells are outside a collision zone on the entry leg. -/
theorem ExtOK.coll {sw : Bool} {p q : Pos} {ta tb ta' tb' : ℕ} {E : Finset Pos}
    (h : ExtOK sw p ta tb ta' tb' E)
    (hq : if sw then bC q = bC p ∧ aC p ≤ aC q else aC q = aC p ∧ bC p ≤ bC q) :
    ∀ e ∈ E, collOut sw q e := by
  intro e he
  have ha := (h e he).1
  cases sw <;> simp only [collOut, boxOut, Bool.false_eq_true, ite_false, ite_true] at ha hq ⊢
    <;> omega

/-! ## Zones are far from other ticks -/

theorem InZ.lo_le {lo hi : ℕ} {x : ℤ} (h : InZ lo hi x) : (lo : ℤ) * gap + 120 ≤ x := by
  obtain ⟨t, h1, -, h3, -⟩ := h
  have : (lo : ℤ) ≤ t := by exact_mod_cast h1
  rw [gap_eq] at *; nlinarith

theorem InZ.le_hi {lo hi : ℕ} {x : ℤ} (h : InZ lo hi x) : x ≤ ((hi : ℤ) - 1) * gap + 180 := by
  obtain ⟨t, -, h2, -, h4⟩ := h
  have : (t : ℤ) ≤ hi - 1 := by omega
  rw [gap_eq] at *; nlinarith

theorem InZ.below {lo hi : ℕ} {x : ℤ} (h : InZ lo hi x) {t : ℕ} (ht : hi ≤ t) :
    x < t * gap + 60 := by
  have h1 := h.le_hi
  have : (hi : ℤ) ≤ t := by exact_mod_cast ht
  rw [gap_eq] at *; nlinarith

theorem InZ.above {lo hi : ℕ} {x : ℤ} (h : InZ lo hi x) {t : ℕ} (ht : t < lo) :
    t * gap + 219 < x := by
  have h1 := h.lo_le
  have : (t : ℤ) + 1 ≤ lo := by exact_mod_cast ht
  rw [gap_eq] at *; nlinarith

/-- A zoned coordinate is clear of the bands of every tick outside its range. -/
theorem InZ.clear {lo hi : ℕ} {x : ℤ} (h : InZ lo hi x) {t : ℕ} (ht : t < lo ∨ hi ≤ t) :
    (x < t * gap + 60 ∨ t * gap + 219 < x) ∧ (x < t * gap + 104 ∨ t * gap + 167 < x) := by
  rcases ht with ht | ht
  · have := h.above ht; exact ⟨Or.inr this, Or.inr (by linarith)⟩
  · have := h.below ht; exact ⟨Or.inl this, Or.inl (by linarith)⟩

/-! ## Transfers to the turn subtree -/

/-- External cells stay external, and safe, for the turn subtree. -/
theorem ExtOK.turn {sw : Bool} {p q : Pos} {ta tb ta' tb' ta₁ tb₁ taT tbT : ℕ} {E : Finset Pos}
    (h : ExtOK sw p ta tb ta' tb' E)
    (hq : if sw then (ta : ℤ) * gap ≤ aC q ∧ aC q ≤ ta * gap + 7 ∧ ta < ta'
          else (tb : ℤ) * gap ≤ bC q ∧ bC q ≤ tb * gap + 7 ∧ tb < tb')
    (h1 : ta ≤ ta₁) (h2 : tb ≤ tb₁) (h3 : taT ≤ ta') (h4 : tbT ≤ tb') :
    ExtOK (!sw) (turnPos sw q) ta₁ tb₁ taT tbT E := by
  intro e he
  obtain ⟨ha, hb, hc⟩ := h e he
  refine ⟨?_, fun t ht1 ht2 => hb t (by omega) (by omega),
    fun t ht1 ht2 => hc t (by omega) (by omega)⟩
  cases sw
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at hq ⊢
    rw [bC_turn_SE, aC_turn_SE]
    have := hc tb le_rfl hq.2.2
    rw [gap_eq] at *; omega
  · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at hq ⊢
    rw [aC_turn_SW, bC_turn_SW]
    have := hb ta le_rfl hq.2.2
    rw [gap_eq] at *; omega

/-- The node's own switch cell is external, and safe, for the turn subtree. -/
theorem node_ext_turn {sw : Bool} {p q : Pos} {acc ta tb taT tbT : ℕ}
    (hs : StateOK sw p acc ta tb)
    (hq : if sw then (ta : ℤ) * gap ≤ aC q ∧ aC q ≤ ta * gap + 7 ∧ bC q = bC p
          else (tb : ℤ) * gap ≤ bC q ∧ bC q ≤ tb * gap + 7 ∧ aC q = aC p) :
    ExtOK (!sw) (turnPos sw q) (if sw then ta + 1 else ta) (if sw then tb else tb + 1) taT tbT
      {swCell sw q} := by
  intro e he
  rw [Finset.mem_singleton] at he
  subst he
  cases sw
  · simp only [StateOK, Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at hs hq ⊢
    rw [aC_cell_SE, bC_cell_SE, bC_turn_SE, aC_turn_SE]
    refine ⟨by omega, fun t ht1 _ => ?_, fun t ht1 _ => ?_⟩
    · have : (ta : ℤ) ≤ t := by exact_mod_cast ht1
      rw [gap_eq] at *; left; nlinarith
    · have : (tb : ℤ) + 1 ≤ t := by exact_mod_cast ht1
      rw [gap_eq] at *; left; nlinarith
  · simp only [StateOK, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at hs hq ⊢
    rw [aC_cell_SW, bC_cell_SW, bC_turn_SW, aC_turn_SW]
    refine ⟨by omega, fun t ht1 _ => ?_, fun t ht1 _ => ?_⟩
    · have : (ta : ℤ) + 1 ≤ t := by exact_mod_cast ht1
      rw [gap_eq] at *; left; nlinarith
    · have : (tb : ℤ) ≤ t := by exact_mod_cast ht1
      rw [gap_eq] at *; left; nlinarith

/-- Cells of the stay subtree are external, and safe, for the turn subtree. -/
theorem stay_ext_turn {sw : Bool} {p q : Pos} {acc ta tb taT tbT ta' tb' : ℕ} {F : Finset Pos}
    (hs : StateOK sw p acc ta tb)
    (hq : if sw then (ta : ℤ) * gap ≤ aC q ∧ aC q ≤ ta * gap + 7 ∧ bC q = bC p
          else (tb : ℤ) * gap ≤ bC q ∧ bC q ≤ tb * gap + 7 ∧ aC q = aC p)
    (hT : (if sw then ta + 1 else ta) ≤ taT ∧ (if sw then tb else tb + 1) ≤ tbT)
    (hF : ∀ o ∈ F, CellOK sw p taT tbT ta' tb' o) :
    ExtOK (!sw) (turnPos sw q) (if sw then ta + 1 else ta) (if sw then tb else tb + 1)
      taT tbT F := by
  intro o ho
  have hz := hF o ho
  cases sw
  · simp only [StateOK, CellOK, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      at hs hq hT hz ⊢
    rw [bC_turn_SE, aC_turn_SE]
    rcases hz with ⟨he, hzb⟩ | ⟨hza, hzb⟩
    · refine ⟨Or.inr (Or.inr ?_), fun t ht1 ht2 => ?_, fun t ht1 ht2 => (hzb.clear (Or.inl ht2)).2⟩
      · have := hzb.lo_le; have : ((tb + 1 : ℕ) : ℤ) ≤ tbT := by exact_mod_cast hT.2
        rw [gap_eq] at *; push_cast at *; nlinarith
      · have : (ta : ℤ) ≤ t := by exact_mod_cast ht1
        rw [he, gap_eq] at *; left; nlinarith
    · refine ⟨Or.inr (Or.inl ?_), fun t ht1 ht2 => (hza.clear (Or.inl ht2)).1,
        fun t ht1 ht2 => (hzb.clear (Or.inl ht2)).2⟩
      have := hzb.lo_le; have : ((tb + 1 : ℕ) : ℤ) ≤ tbT := by exact_mod_cast hT.2
      rw [gap_eq] at *; push_cast at *; nlinarith
  · simp only [StateOK, CellOK, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      at hs hq hT hz ⊢
    rw [aC_turn_SW, bC_turn_SW]
    rcases hz with ⟨he, hza⟩ | ⟨hza, hzb⟩
    · refine ⟨Or.inr (Or.inl ?_), fun t ht1 ht2 => (hza.clear (Or.inl ht2)).1, fun t ht1 ht2 => ?_⟩
      · have := hza.lo_le; have : ((ta + 1 : ℕ) : ℤ) ≤ taT := by exact_mod_cast hT.1
        rw [gap_eq] at *; push_cast at *; nlinarith
      · have : (tb : ℤ) ≤ t := by exact_mod_cast ht1
        rw [he, gap_eq] at *; left; nlinarith
    · refine ⟨Or.inr (Or.inl ?_), fun t ht1 ht2 => (hza.clear (Or.inl ht2)).1,
        fun t ht1 ht2 => (hzb.clear (Or.inl ht2)).2⟩
      have := hza.lo_le; have : ((ta + 1 : ℕ) : ℤ) ≤ taT := by exact_mod_cast hT.1
      rw [gap_eq] at *; push_cast at *; nlinarith

/-- Cells of the turn subtree (zoned in the parent's first ticks) are external, and safe, for
the stay subtree. -/
theorem turn_ext_stay {sw : Bool} {p : Pos} {acc ta tb taT tbT ta' tb' : ℕ} {F : Finset Pos}
    (hs : StateOK sw p acc ta tb)
    (hF : ∀ o ∈ F, InZ ta taT (aC o) ∧ InZ tb tbT (bC o)) :
    ExtOK sw p taT tbT ta' tb' F := by
  intro o ho
  obtain ⟨hza, hzb⟩ := hF o ho
  refine ⟨?_, fun t ht1 _ => (hza.clear (Or.inr ht1)).1, fun t ht1 _ => (hzb.clear (Or.inr ht1)).2⟩
  have h1 := hza.lo_le; have h2 := hzb.lo_le
  cases sw <;> simp only [StateOK, Bool.false_eq_true, ite_false, ite_true] at hs ⊢ <;>
    rw [gap_eq] at * <;> omega

/-! ## Where a node's head lands, and its turn subtree's cells -/

/-- The head of the node at state `(sw, p, acc)` lands within 7 of its tick, at the leg's level. -/
theorem head_bounds {sw : Bool} {p : Pos} {acc ta tb : ℕ} (hs : StateOK sw p acc ta tb) :
    if sw then (ta : ℤ) * gap ≤ aC (adv sw p (acc + tickD (coordAlong sw p acc)
        ((if sw then ta else tb) * gap))) ∧
      aC (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))) ≤
        ta * gap + 7 ∧
      bC (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))) = bC p
    else (tb : ℤ) * gap ≤ bC (adv sw p (acc + tickD (coordAlong sw p acc)
        ((if sw then ta else tb) * gap))) ∧
      bC (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))) ≤
        tb * gap + 7 ∧
      aC (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))) = aC p := by
  have hl := head_lands hs
  dsimp only at hl
  cases sw
  · simp only [Bool.false_eq_true, ite_false] at hl ⊢
    rw [adv_along_SE, aC_adv_SE]; exact ⟨hl.1, hl.2, rfl⟩
  · simp only [ite_true] at hl ⊢
    rw [adv_along_SW, bC_adv_SW]; exact ⟨hl.1, hl.2, rfl⟩

/-- Every cell of a node's turn subtree is inner from the parent's point of view: both
coordinates lie in zones of the ticks from the node's own tick up to the turn subtree's end. -/
theorem turn_cells_inner {sw : Bool} {p : Pos} {acc ta tb : ℕ} (hs : StateOK sw p acc ta tb)
    (hi : BTree) (par : Bool) (c : ℕ) :
    ∀ o ∈ ((compileL hi par c (!sw)
        (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
        0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).1.cells (!sw)
        (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
        0).map Prod.fst,
      InZ ta (compileL hi par c (!sw)
          (turnPos sw (adv sw p
            (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
          0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).2.1 (aC o) ∧
        InZ tb (compileL hi par c (!sw)
          (turnPos sw (adv sw p
            (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
          0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).2.2 (bC o) := by
  have hT := stateOK_turn hs
  have hb := head_bounds hs
  have hz := compileL_cells_zone hi par c (!sw) _ 0 _ _ hT
  have hc := compileL_counters hi par c (!sw)
    (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
    0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)
  generalize compileL hi par c (!sw)
    (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
    0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1) = r at *
  generalize adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap)) = q at *
  intro o ho
  rcases hz o ho with ⟨he, hzz⟩ | ⟨ha, hbz⟩
  · cases sw
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at he hzz hc hb
      refine ⟨hzz.mono le_rfl le_rfl, ⟨tb, le_rfl, by omega, ?_⟩⟩
      rw [he, bC_turn_SE]; unfold Z; constructor <;> linarith [hb.1, hb.2.1]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at he hzz hc hb
      refine ⟨⟨ta, le_rfl, by omega, ?_⟩, hzz.mono le_rfl le_rfl⟩
      rw [he, aC_turn_SW]; unfold Z; constructor <;> linarith [hb.1, hb.2.1]
  · cases sw
    · simp only [Bool.false_eq_true, ite_false] at ha hbz
      exact ⟨ha, hbz.mono (by omega) le_rfl⟩
    · simp only [ite_true] at ha hbz
      exact ⟨ha.mono (by omega) le_rfl, hbz⟩

/-! ## One leg of the test at a turning node -/

/-- The arithmetic test's step at a turning node, given the leg's checks and the rest. -/
theorem leg_turn_ok {O KT : Finset Pos} {sw : Bool} {p : Pos} {D : ℕ} {rest : List ℕ}
    (hstraight : ∀ o ∈ O, straightOut sw p D o)
    (hK : ∀ k ∈ insert (swCell sw (adv sw p D)) KT, aheadP sw (adv sw p D) k)
    (hcoll : ∀ o ∈ O.erase (swCell sw (adv sw p D)), collOut sw (adv sw p D) o)
    (hKT : ∀ k ∈ KT, aheadP (!sw) (turnPos sw (adv sw p D)) k)
    (hnot : swCell sw (adv sw p D) ∉ KT)
    (hrest : stairCheck O KT (!sw) (turnPos sw (adv sw p D)) rest = true) :
    stairCheck O (insert (swCell sw (adv sw p D)) KT) sw p (D :: rest) = true := by
  simp only [stairCheck, Bool.and_eq_true, decide_eq_true_eq, Finset.erase_insert hnot]
  exact ⟨⟨⟨⟨⟨hstraight, hK⟩, Finset.mem_insert_self _ _⟩, hcoll⟩, hKT⟩, hrest⟩

/-! ## Far-away facts for the leg checks -/

theorem aC_adv (p : Pos) (n : ℕ) : aC (adv true p n) = aC p + 8 * n := aC_adv_SW p n

/-- Turn-subtree cells (zoned from the node's ticks) are clear of everything on this leg. -/
theorem turn_cell_far {sw : Bool} {p : Pos} {acc ta tb hiA hiB : ℕ} {n : ℕ} {o : Pos}
    (hs : StateOK sw p acc ta tb)
    (hq : if sw then (ta : ℤ) * gap ≤ aC (adv sw p n) ∧ aC (adv sw p n) ≤ ta * gap + 7 ∧
            bC (adv sw p n) = bC p
          else (tb : ℤ) * gap ≤ bC (adv sw p n) ∧ bC (adv sw p n) ≤ tb * gap + 7 ∧
            aC (adv sw p n) = aC p)
    (ho : InZ ta hiA (aC o) ∧ InZ tb hiB (bC o)) :
    straightOut sw p n o ∧ collOut sw (adv sw p n) o ∧ aheadP sw (adv sw p n) o ∧
      aheadP (!sw) (turnPos sw (adv sw p n)) o ∧ o ≠ swCell sw (adv sw p n) := by
  have h1 := ho.1.lo_le; have h2 := ho.2.lo_le
  cases sw
  · simp only [StateOK, Bool.false_eq_true, ite_false] at hs hq
    simp only [straightOut, collOut, aheadP, boxOut, Bool.false_eq_true, ite_false,
      Bool.not_false, ite_true]
    simp only [aC_turn_SE, hq.2.2]
    refine ⟨by rw [gap_eq] at *; omega, by rw [gap_eq] at *; omega, by rw [gap_eq] at *; omega,
      by rw [gap_eq] at *; omega, fun e => ?_⟩
    rw [e, aC_cell_SE, hq.2.2] at h1; rw [gap_eq] at *; omega
  · simp only [StateOK, ite_true] at hs hq
    simp only [straightOut, collOut, aheadP, boxOut, ite_true, Bool.not_true,
      Bool.false_eq_true, ite_false]
    simp only [bC_turn_SW, hq.2.2]
    refine ⟨by rw [gap_eq] at *; omega, by rw [gap_eq] at *; omega, by rw [gap_eq] at *; omega,
      by rw [gap_eq] at *; omega, fun e => ?_⟩
    rw [e, bC_cell_SW, hq.2.2] at h2; rw [gap_eq] at *; omega

/-- Stay-subtree cells are clear of this leg's straight road and collision zone. -/
theorem stay_cell_far {sw : Bool} {p : Pos} {acc ta tb taT tbT ta' tb' : ℕ} {n : ℕ} {o : Pos}
    (hs : StateOK sw p acc ta tb)
    (hq : if sw then (ta : ℤ) * gap ≤ aC (adv sw p n) ∧ aC (adv sw p n) ≤ ta * gap + 7 ∧
            bC (adv sw p n) = bC p
          else (tb : ℤ) * gap ≤ bC (adv sw p n) ∧ bC (adv sw p n) ≤ tb * gap + 7 ∧
            aC (adv sw p n) = aC p)
    (hT : (if sw then ta + 1 else ta) ≤ taT ∧ (if sw then tb else tb + 1) ≤ tbT)
    (ho : CellOK sw p taT tbT ta' tb' o) :
    straightOut sw p n o ∧ collOut sw (adv sw p n) o := by
  cases sw
  · simp only [StateOK, CellOK, Bool.false_eq_true, ite_false] at hs hq hT ho
    have hn : bC (adv false p n) = bC p + 8 * n := bC_adv_SE p n
    simp only [straightOut, collOut, boxOut, Bool.false_eq_true, ite_false]
    rw [hq.2.2]
    have h3 : ((tb + 1 : ℕ) : ℤ) ≤ tbT := by exact_mod_cast hT.2
    have h4 : (ta : ℤ) ≤ taT := by exact_mod_cast hT.1
    rcases ho with ⟨he, hz⟩ | ⟨ha, hb⟩
    · have := hz.lo_le
      rw [gap_eq] at *; push_cast at *
      exact ⟨Or.inr (Or.inr (Or.inr (by nlinarith))), Or.inr (Or.inr (Or.inr (by nlinarith)))⟩
    · have := ha.lo_le
      rw [gap_eq] at *; push_cast at *
      exact ⟨Or.inr (Or.inl (by nlinarith)), Or.inr (Or.inl (by nlinarith))⟩
  · simp only [StateOK, CellOK, ite_true] at hs hq hT ho
    have hn : aC (adv true p n) = aC p + 8 * n := aC_adv_SW p n
    simp only [straightOut, collOut, boxOut, ite_true]
    rw [hq.2.2]
    have h3 : ((ta + 1 : ℕ) : ℤ) ≤ taT := by exact_mod_cast hT.1
    have h4 : (tb : ℤ) ≤ tbT := by exact_mod_cast hT.2
    rcases ho with ⟨he, hz⟩ | ⟨ha, hb⟩
    · have := hz.lo_le
      rw [gap_eq] at *; push_cast at *
      exact ⟨Or.inr (Or.inl (by nlinarith)), Or.inr (Or.inl (by nlinarith))⟩
    · have := hb.lo_le
      rw [gap_eq] at *; push_cast at *
      exact ⟨Or.inr (Or.inr (Or.inr (by nlinarith))), Or.inr (Or.inr (Or.inr (by nlinarith)))⟩

/-- The node's own cell is clear of its own straight road, and ahead of its head. -/
theorem node_cell_far {sw : Bool} {p : Pos} (n : ℕ) :
    straightOut sw p n (swCell sw (adv sw p n)) ∧
      aheadP sw (adv sw p n) (swCell sw (adv sw p n)) := by
  cases sw
  · simp only [straightOut, aheadP, boxOut, Bool.false_eq_true, ite_false]
    rw [bC_cell_SE, bC_adv_SE]; constructor <;> omega
  · simp only [straightOut, aheadP, boxOut, ite_true]
    rw [aC_cell_SW, aC_adv_SW]; constructor <;> omega

/-! ## The main induction -/

/-- **Separation for every tree.** For a compiled subtree, any input `x` (with the constant bit
set) and any safe external cells `E`, the subtree's path passes the arithmetic test against all
black cells: `E` together with the subtree's own black cells. -/
theorem compileL_check (x : ℕ → Bool) (c : ℕ) (hc : x c = true) :
    ∀ (t : BTree) (par sw : Bool) (p : Pos) (acc ta tb : ℕ) (E : Finset Pos),
      StateOK sw p acc ta tb →
      ExtOK sw p ta tb (compileL t par c sw p acc ta tb).2.1
        (compileL t par c sw p acc ta tb).2.2 E →
      stairCheck (E ∪ blackOf ((compileL t par c sw p acc ta tb).1.cells sw p acc) x)
        ((compileL t par c sw p acc ta tb).1.path x sw p acc).2.toFinset sw p
        ((compileL t par c sw p acc ta tb).1.path x sw p acc).1 = true
  | .leaf b, par, sw, p, acc, ta, tb, E, hs, hE => by
    by_cases hb : b = par
    · have e : compileL (.leaf b) par c sw p acc ta tb = (.leaf, ta, tb) := by
        unfold compileL; simp only [hb, ite_true]
      rw [e] at hE ⊢
      simp only [DTree.cells, DTree.path, stairCheck, decide_eq_true_eq]
      intro o ho
      simp only [blackOf, List.filter_nil, List.map_nil, List.toFinset_nil,
        Finset.union_empty] at ho
      exact hE.final o ho
    · have e : compileL (.leaf b) par c sw p acc ta tb =
          (.node c true (tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap)) .leaf .leaf,
            if sw then ta + 1 else ta, if sw then tb else tb + 1) := by
        unfold compileL; simp only [hb, ite_false]
      rw [e] at hE ⊢
      have hq := head_bounds hs
      have hnT := node_ext_turn (taT := if sw then ta + 1 else ta)
        (tbT := if sw then tb else tb + 1) hs hq
      generalize tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap) = D at *
      simp only [DTree.cells, DTree.path, hc, ite_true, List.append_nil, List.toFinset_cons,
        List.toFinset_nil]
      rw [blackOf_cons]
      simp only [hc, ite_true, blackOf, List.filter_nil, List.map_nil, List.toFinset_nil,
        Finset.union_empty]
      have hqT : if sw then (ta : ℤ) * gap ≤ aC (adv sw p (acc + D)) ∧
            aC (adv sw p (acc + D)) ≤ ta * gap + 7 ∧ ta < (if sw then ta + 1 else ta)
          else (tb : ℤ) * gap ≤ bC (adv sw p (acc + D)) ∧
            bC (adv sw p (acc + D)) ≤ tb * gap + 7 ∧ tb < (if sw then tb else tb + 1) := by
        cases sw <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hq ⊢ <;>
          exact ⟨hq.1, hq.2.1, by omega⟩
      have hEt := hE.turn (q := adv sw p (acc + D)) (ta₁ := if sw then ta + 1 else ta)
        (tb₁ := if sw then tb else tb + 1) (taT := if sw then ta + 1 else ta)
        (tbT := if sw then tb else tb + 1) hqT
        (by cases sw <;> simp) (by cases sw <;> simp) le_rfl le_rfl
      apply leg_turn_ok
      · intro o ho
        rcases Finset.mem_union.1 ho with ho | ho
        · exact hE.straight _ o ho
        · rw [Finset.mem_singleton] at ho; subst ho; exact (node_cell_far _).1
      · intro k hk
        rw [Finset.insert_empty, Finset.mem_singleton] at hk; subst hk
        exact (node_cell_far _).2
      · intro o ho
        obtain ⟨hne, ho⟩ := Finset.mem_erase.1 ho
        rcases Finset.mem_union.1 ho with ho | ho
        · refine hE.coll ?_ o ho
          cases sw
          · simp only [Bool.false_eq_true, ite_false, StateOK] at hq hs ⊢
            exact ⟨hq.2.2, by rw [gap_eq] at *; omega⟩
          · simp only [ite_true, StateOK] at hq hs ⊢
            exact ⟨hq.2.2, by rw [gap_eq] at *; omega⟩
        · exact absurd (Finset.mem_singleton.1 ho) hne
      · intro k hk; simp at hk
      · simp
      · simp only [stairCheck, decide_eq_true_eq]
        exact (hEt.union hnT).final
  | .br v lo hi, par, sw, p, acc, ta, tb, E, hs, hE => by
    -- all facts first
    have hq := head_bounds hs
    have hTin := turn_cells_inner hs hi (!par) c
    have hcT := compileL_counters hi (!par) c (!sw)
      (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
      0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)
    have hsT := stateOK_turn hs
    have hsS := stateOK_stay hs hcT.1 hcT.2
    have hzS := compileL_cells_zone lo par c sw p _ _ _ hsS
    have hcS := compileL_counters lo par c sw p
      (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))
      (compileL hi (!par) c (!sw)
        (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
        0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).2.1
      (compileL hi (!par) c (!sw)
        (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
        0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).2.2
    have IHT := compileL_check x c hc hi (!par) (!sw)
      (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
      0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)
    have IHS := compileL_check x c hc lo par sw p
      (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))
      (compileL hi (!par) c (!sw)
        (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
        0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).2.1
      (compileL hi (!par) c (!sw)
        (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
        0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).2.2
    unfold compileL at hE ⊢
    simp only at hE ⊢
    generalize tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap) = D at *
    generalize compileL hi (!par) c (!sw) (turnPos sw (adv sw p (acc + D))) 0
      (if sw then ta + 1 else ta) (if sw then tb else tb + 1) = rT at *
    generalize compileL lo par c sw p (acc + D) rT.2.1 rT.2.2 = rS at *
    simp only [DTree.cells, DTree.path]
    rw [blackOf_cons, blackOf_append]
    have hTb : ∀ o ∈ blackOf (rT.1.cells (!sw) (turnPos sw (adv sw p (acc + D))) 0) x,
        InZ ta rT.2.1 (aC o) ∧ InZ tb rT.2.2 (bC o) := fun o ho => hTin o (blackOf_cells ho)
    have hSb : ∀ o ∈ blackOf (rS.1.cells sw p (acc + D)) x,
        CellOK sw p rT.2.1 rT.2.2 rS.2.1 rS.2.2 o :=
      fun o ho => hzS o (blackOf_cells ho)
    have hTrS : rT.2.1 ≤ rS.2.1 ∧ rT.2.2 ≤ rS.2.2 := hcS
    by_cases hv : x v = true
    · -- the ant turns here
      simp only [hv, ite_true, List.toFinset_cons]
      have hqT : if sw then (ta : ℤ) * gap ≤ aC (adv sw p (acc + D)) ∧
            aC (adv sw p (acc + D)) ≤ ta * gap + 7 ∧ ta < rS.2.1
          else (tb : ℤ) * gap ≤ bC (adv sw p (acc + D)) ∧
            bC (adv sw p (acc + D)) ≤ tb * gap + 7 ∧ tb < rS.2.2 := by
        cases sw <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hq hcT ⊢ <;>
          exact ⟨hq.1, hq.2.1, by omega⟩
      have hEt := hE.turn (q := adv sw p (acc + D)) (ta₁ := if sw then ta + 1 else ta)
        (tb₁ := if sw then tb else tb + 1) (taT := rT.2.1) (tbT := rT.2.2) hqT
        (by cases sw <;> simp) (by cases sw <;> simp) hTrS.1 hTrS.2
      have hnT := node_ext_turn (taT := rT.2.1) (tbT := rT.2.2) hs hq
      have hsT' := stay_ext_turn (q := adv sw p (acc + D)) hs hq hcT hSb
      have hrest := IHT (E ∪ {swCell sw (adv sw p (acc + D))} ∪
        blackOf (rS.1.cells sw p (acc + D)) x) hsT ((hEt.union hnT).union hsT')
      have hO : E ∪ ({swCell sw (adv sw p (acc + D))} ∪
            (blackOf (rT.1.cells (!sw) (turnPos sw (adv sw p (acc + D))) 0) x ∪
              blackOf (rS.1.cells sw p (acc + D)) x)) =
          E ∪ {swCell sw (adv sw p (acc + D))} ∪ blackOf (rS.1.cells sw p (acc + D)) x ∪
            blackOf (rT.1.cells (!sw) (turnPos sw (adv sw p (acc + D))) 0) x := by
        ext o; simp only [Finset.mem_union]; tauto
      rw [hO]
      apply leg_turn_ok _ _ _ _ _ hrest
      · intro o ho
        rcases Finset.mem_union.1 ho with ho | ho
        · rcases Finset.mem_union.1 ho with ho | ho
          · rcases Finset.mem_union.1 ho with ho | ho
            · exact hE.straight _ o ho
            · rw [Finset.mem_singleton] at ho; subst ho; exact (node_cell_far _).1
          · exact (stay_cell_far hs hq hcT (hSb o ho)).1
        · exact (turn_cell_far hs hq (hTb o ho)).1
      · intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact (node_cell_far _).2
        · obtain ⟨cc, hcc, rfl, -⟩ := DTree.path_cells _ x _ _ _ _ (List.mem_toFinset.1 hk)
          exact (turn_cell_far hs hq
            (hTin _ (List.mem_map_of_mem hcc))).2.2.1
      · intro o ho
        obtain ⟨hne, ho⟩ := Finset.mem_erase.1 ho
        rcases Finset.mem_union.1 ho with ho | ho
        · rcases Finset.mem_union.1 ho with ho | ho
          · rcases Finset.mem_union.1 ho with ho | ho
            · refine hE.coll ?_ o ho
              cases sw
              · simp only [Bool.false_eq_true, ite_false, StateOK] at hq hs ⊢
                exact ⟨hq.2.2, by rw [gap_eq] at *; omega⟩
              · simp only [ite_true, StateOK] at hq hs ⊢
                exact ⟨hq.2.2, by rw [gap_eq] at *; omega⟩
            · exact absurd (Finset.mem_singleton.1 ho) hne
          · exact (stay_cell_far hs hq hcT (hSb o ho)).2
        · exact (turn_cell_far hs hq (hTb o ho)).2.1
      · intro k hk
        obtain ⟨cc, hcc, rfl, -⟩ := DTree.path_cells _ x _ _ _ _ (List.mem_toFinset.1 hk)
        exact (turn_cell_far hs hq
          (hTin _ (List.mem_map_of_mem hcc))).2.2.2.1
      · intro hk
        obtain ⟨cc, hcc, h1, -⟩ := DTree.path_cells _ x _ _ _ _ (List.mem_toFinset.1 hk)
        exact (turn_cell_far hs hq
          (hTin _ (List.mem_map_of_mem hcc))).2.2.2.2 h1
    · -- the ant drives on
      simp only [hv, Bool.false_eq_true, ite_false, Finset.empty_union]
      have hEs := (hE.narrow (ta₂ := rT.2.1) (tb₂ := rT.2.2)
        (by cases sw <;> simp at hcT <;> omega) (by cases sw <;> simp at hcT <;> omega)
        le_rfl le_rfl).union (turn_ext_stay (ta' := rS.2.1) (tb' := rS.2.2) hs hTb)
      have h := IHS (E ∪ blackOf (rT.1.cells (!sw) (turnPos sw (adv sw p (acc + D))) 0) x) hsS hEs
      rwa [Finset.union_assoc] at h

/-! ## The general theorem -/

theorem DTree.black_eq (T : DTree) (x : ℕ → Bool) : T.black x = blackOf (T.cells true 0 0) x := rfl

/-- **Every decision tree, and hence every Boolean function, is computed by the ant.** Compile
any decision tree `t` (with a constant input bit `c`, always `true`). For every input `x`, the
ant on the grid with `x` written into it ends on a highway, heading south-east if and only if
`t` evaluates to `true` on `x`. -/
theorem ant_computes (t : BTree) (c : ℕ) (x : ℕ → Bool) (hc : x c = true) :
    ∃ T, IsHighway (seed.addBlack ((compileL t false c true 0 0 1 1).1.black x)) T 104 ∧
      ((run (T + 104) (seed.addBlack ((compileL t false c true 0 0 1 1).1.black x))).pos -
        (run T (seed.addBlack ((compileL t false c true 0 0 1 1).1.black x))).pos = shiftSE ↔
          t.eval x = true) := by
  have hst : StateOK true 0 0 1 1 := by
    simp only [StateOK, ite_true]; rw [gap_eq]; decide
  have hext : ExtOK true 0 1 1 (compileL t false c true 0 0 1 1).2.1
      (compileL t false c true 0 0 1 1).2.2 ∅ := fun e he => by simp at he
  have hcheck := compileL_check x c hc t false true 0 0 1 1 ∅ hst hext
  rw [Finset.empty_union, ← DTree.black_eq] at hcheck
  have hstart : ∀ q ∈ ((compileL t false c true 0 0 1 1).1.path x true 0 0).2, 0 ≤ aC q := by
    intro q hq
    obtain ⟨cc, hcc, rfl, -⟩ := DTree.path_cells _ x _ _ _ q hq
    have hz := compileL_cells_zone t false c true 0 0 1 1 hst cc.1 (List.mem_map_of_mem hcc)
    rcases hz with ⟨-, hz⟩ | ⟨hz, -⟩
    · simp only [ite_true] at hz
      have := hz.lo_le; rw [gap_eq] at this; push_cast at this; linarith
    · have := hz.lo_le; rw [gap_eq] at this; push_cast at this; linarith
  have key := (compileL t false c true 0 0 1 1).1.correct x hcheck hstart
  refine ⟨_, key.1, ?_⟩
  rw [key.2]
  have hpar := compileL_parity x c hc t false true 0 0 1 1
  simp only [Bool.false_xor] at hpar
  rw [← hpar]
  generalize ((compileL t false c true 0 0 1 1).1.path x true 0 0).1.length = n
  by_cases h : n % 2 = 0
  · have h1 : decide (n % 2 = 1) = false := decide_eq_false (by omega)
    rw [h1, ite_eq_left_of_eq_true _ _ (eq_true h)]
    decide
  · have h1 : decide (n % 2 = 1) = true := decide_eq_true (by omega)
    rw [h1, ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

end Ant
