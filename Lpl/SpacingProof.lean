import Lpl.Spacing

/-!
# Towards the general spacing theorem: where the compiler puts things

The tick layout (`compileL`) places each switch on its own multiple of `gap`. This file proves
the coordinate facts the general geometric theorem rests on.

* `tickD_spec`: a head short of its target tick lands within 7 of it.
* `StateOK` and `compileL_counters`: the compiler's state invariant (the head is behind the
  next tick in its direction of travel, and its level in the other direction is below the next
  tick there) and the monotonicity of the tick counters.
* `compileL_cells_zone`: **every switch cell lies in a known zone.** It is either on the entry
  leg (at a known level, between the subtree's first and last ticks) or "inner", with both
  coordinates in zones `Z t = [t·gap + 120, t·gap + 180]` of ticks belonging to the subtree.
-/

namespace Ant

/-! ## Coordinates of the moves -/

theorem aC_adv_SW (p : Pos) (n : ℕ) : aC (adv true p n) = aC p + 8 * n := by
  simp [adv, aC_add, aC_nsmul]
theorem bC_adv_SW (p : Pos) (n : ℕ) : bC (adv true p n) = bC p := by
  simp [adv, bC_add, bC_nsmul]
theorem aC_adv_SE (p : Pos) (n : ℕ) : aC (adv false p n) = aC p := by
  simp [adv, aC_add, aC_rot3, bC_nsmul]
theorem bC_adv_SE (p : Pos) (n : ℕ) : bC (adv false p n) = bC p + 8 * n := by
  simp [adv, bC_add, bC_rot3, aC_nsmul]

theorem aC_turn_SW (q : Pos) : aC (turnPos true q) = aC q + 166 := by
  simp [turnPos, aC_add, aC_gL]
theorem bC_turn_SW (q : Pos) : bC (turnPos true q) = bC q + 26 := by
  simp [turnPos, bC_add, bC_gL]
theorem aC_turn_SE (q : Pos) : aC (turnPos false q) = aC q + 34 := by
  simp [turnPos, aC_add, aC_gR]
theorem bC_turn_SE (q : Pos) : bC (turnPos false q) = bC q + 122 := by
  simp [turnPos, bC_add, bC_gR]

theorem aC_cell_SW (q : Pos) : aC (swCell true q) = aC q + 168 := by
  simp only [swCell, ite_true, apply_SW, aC_add]; rw [show aC cellL = 168 by decide]
theorem bC_cell_SW (q : Pos) : bC (swCell true q) = bC q + 4 := by
  simp only [swCell, ite_true, apply_SW, bC_add]; rw [show bC cellL = 4 by decide]
theorem aC_cell_SE (q : Pos) : aC (swCell false q) = aC q := by
  simp only [swCell, Bool.false_eq_true, ite_false, apply_SE, aC_add, aC_rot3]
  rw [show bC cellR = 0 by decide]; ring
theorem bC_cell_SE (q : Pos) : bC (swCell false q) = bC q + 164 := by
  simp only [swCell, Bool.false_eq_true, ite_false, apply_SE, bC_add, bC_rot3]
  rw [show aC cellR = 164 by decide]

/-! ## Landing on a tick -/

/-- **A head short of its target lands within 7 of it.** -/
theorem tickD_spec {cur target : ℤ} (h : cur < target) :
    target ≤ cur + 8 * (tickD cur target : ℤ) ∧ cur + 8 * (tickD cur target : ℤ) ≤ target + 7 := by
  unfold tickD
  have h1 : 1 ≤ (target - cur + 7) / 8 := by omega
  have h2 : (((target - cur + 7) / 8).toNat : ℤ) = (target - cur + 7) / 8 :=
    Int.toNat_of_nonneg (by omega)
  have h3 : max 1 ((target - cur + 7) / 8).toNat = ((target - cur + 7) / 8).toNat := by omega
  rw [h3, h2]
  omega

theorem gap_eq : gap = 1024 := rfl

/-! ## The compiler's state invariant and counters -/

/-- The head is behind the next tick in its direction of travel, and its level in the other
direction is below the next tick there. -/
def StateOK (sw : Bool) (p : Pos) (acc ta tb : ℕ) : Prop :=
  if sw then aC p + 8 * acc < ta * gap ∧ bC p + 26 < tb * gap
  else bC p + 8 * acc < tb * gap ∧ aC p + 34 < ta * gap

/-- The tick counters never decrease. -/
theorem compileL_counters : ∀ (t : BTree) (par : Bool) (c : ℕ) (sw : Bool) (p : Pos)
    (acc ta tb : ℕ),
    ta ≤ (compileL t par c sw p acc ta tb).2.1 ∧ tb ≤ (compileL t par c sw p acc ta tb).2.2
  | .leaf b, par, c, sw, p, acc, ta, tb => by
    unfold compileL; split_ifs <;> cases sw <;> simp
  | .br v lo hi, par, c, sw, p, acc, ta, tb => by
    unfold compileL
    simp only
    set d := tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap) with hd
    set rT := compileL hi (!par) c (!sw) (turnPos sw (adv sw p (acc + d))) 0
      (if sw then ta + 1 else ta) (if sw then tb else tb + 1) with hrT
    have hT := compileL_counters hi (!par) c (!sw) (turnPos sw (adv sw p (acc + d))) 0
      (if sw then ta + 1 else ta) (if sw then tb else tb + 1)
    rw [← hrT] at hT
    have hS := compileL_counters lo par c sw p (acc + d) rT.2.1 rT.2.2
    cases sw <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hT hS ⊢ <;> omega

/-! ## The state invariant passes to both subtrees -/

theorem coordAlong_add (sw : Bool) (p : Pos) (a b : ℕ) :
    coordAlong sw p (a + b) = coordAlong sw p a + 8 * b := by
  cases sw <;> simp [coordAlong] <;> ring

theorem coordAlong_head (sw : Bool) (p : Pos) (n : ℕ) :
    coordAlong sw p n = if sw then aC (adv true p n) else bC (adv false p n) := by
  cases sw <;> simp [coordAlong, aC_adv_SW, bC_adv_SE]

theorem adv_along_SW (p : Pos) (n : ℕ) : aC (adv true p n) = coordAlong true p n := by
  simp [coordAlong, aC_adv_SW]
theorem adv_along_SE (p : Pos) (n : ℕ) : bC (adv false p n) = coordAlong false p n := by
  simp [coordAlong, bC_adv_SE]

/-- Where the switch head lands: within 7 of its tick. -/
theorem head_lands {sw : Bool} {p : Pos} {acc ta tb : ℕ} (h : StateOK sw p acc ta tb) :
    let t : ℕ := if sw then ta else tb
    let d := tickD (coordAlong sw p acc) (t * gap)
    (t : ℤ) * gap ≤ coordAlong sw p (acc + d) ∧ coordAlong sw p (acc + d) ≤ t * gap + 7 := by
  intro t d
  have hlt : coordAlong sw p acc < (t : ℤ) * gap := by
    cases sw <;> simp only [StateOK, coordAlong, t, ite_true, ite_false, Bool.false_eq_true] at h ⊢
      <;> exact h.1
  rw [coordAlong_add]
  exact tickD_spec hlt

/-! ## Zones -/

/-- The zone of tick `t`: `[t·gap + 120, t·gap + 180]`. -/
def Z (t : ℕ) (x : ℤ) : Prop := (t : ℤ) * gap + 120 ≤ x ∧ x ≤ (t : ℤ) * gap + 180

/-- `x` lies in the zone of some tick in `[lo, hi)`. -/
def InZ (lo hi : ℕ) (x : ℤ) : Prop := ∃ t, lo ≤ t ∧ t < hi ∧ Z t x

theorem InZ.mono {lo hi lo' hi' : ℕ} {x : ℤ} (h : InZ lo' hi' x) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) :
    InZ lo hi x := by
  obtain ⟨t, ht1, ht2, hz⟩ := h
  exact ⟨t, by omega, by omega, hz⟩

/-- Where a cell of a compiled subtree can be: on the entry leg (at the entry level, in a zone
along the leg), or inner (both coordinates in zones of the subtree's ticks). -/
def CellOK (sw : Bool) (p : Pos) (ta tb ta' tb' : ℕ) (o : Pos) : Prop :=
  ((if sw then bC o = bC p + 4 else aC o = aC p) ∧
    (if sw then InZ ta ta' (aC o) else InZ tb tb' (bC o))) ∨
  (InZ ta ta' (aC o) ∧ InZ tb tb' (bC o))

theorem CellOK.mono {sw : Bool} {p : Pos} {ta tb ta' tb' ta₂ tb₂ ta₂' tb₂' : ℕ} {o : Pos}
    (h : CellOK sw p ta₂ tb₂ ta₂' tb₂' o) (h1 : ta ≤ ta₂) (h2 : tb ≤ tb₂) (h3 : ta₂' ≤ ta')
    (h4 : tb₂' ≤ tb') : CellOK sw p ta tb ta' tb' o := by
  rcases h with ⟨he, hz⟩ | ⟨ha, hb⟩
  · left; refine ⟨he, ?_⟩
    cases sw
    · exact InZ.mono hz h2 h4
    · exact InZ.mono hz h1 h3
  · exact Or.inr ⟨ha.mono h1 h3, hb.mono h2 h4⟩

/-! ## Cells of a compiled subtree lie in zones -/

/-- The node's own switch cell is on the entry leg, in the zone of the node's tick. -/
theorem node_cell_ok {sw : Bool} {p : Pos} {acc ta tb : ℕ} (h : StateOK sw p acc ta tb)
    (ta' tb' : ℕ) (hta : sw = true → ta < ta') (htb : sw = false → tb < tb') :
    CellOK sw p ta tb ta' tb'
      (swCell sw (adv sw p
        (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap)))) := by
  have hl := head_lands h
  left
  cases sw
  · simp only [Bool.false_eq_true, ite_false] at hl ⊢
    rw [coordAlong_head] at hl
    simp only [Bool.false_eq_true, ite_false] at hl
    refine ⟨by rw [aC_cell_SE, aC_adv_SE], tb, le_rfl, htb rfl, ?_⟩
    rw [bC_cell_SE]; unfold Z; constructor <;> linarith [hl.1, hl.2]
  · simp only [ite_true] at hl ⊢
    rw [coordAlong_head] at hl
    simp only [ite_true] at hl
    refine ⟨by rw [bC_cell_SW, bC_adv_SW], ta, le_rfl, hta rfl, ?_⟩
    rw [aC_cell_SW]; unfold Z; constructor <;> linarith [hl.1, hl.2]

/-- The state invariant passes to the turn subtree. -/
theorem stateOK_turn {sw : Bool} {p : Pos} {acc ta tb : ℕ} (h : StateOK sw p acc ta tb) :
    StateOK (!sw)
      (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
      0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1) := by
  have hl := head_lands h
  cases sw
  · simp only [StateOK, Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at h hl ⊢
    rw [aC_turn_SE, bC_turn_SE, aC_adv_SE, adv_along_SE]
    rw [gap_eq] at *
    push_cast at *
    constructor <;> linarith [hl.1, hl.2, h.1, h.2]
  · simp only [StateOK, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at h hl ⊢
    rw [aC_turn_SW, bC_turn_SW, bC_adv_SW, adv_along_SW]
    rw [gap_eq] at *
    push_cast at *
    constructor <;> linarith [hl.1, hl.2, h.1, h.2]

/-- The state invariant passes to the stay subtree (whose counters are at least one tick on). -/
theorem stateOK_stay {sw : Bool} {p : Pos} {acc ta tb ta₂ tb₂ : ℕ} (h : StateOK sw p acc ta tb)
    (h1 : (if sw then ta + 1 else ta) ≤ ta₂) (h2 : (if sw then tb else tb + 1) ≤ tb₂) :
    StateOK sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap)) ta₂ tb₂ := by
  have hl := head_lands h
  cases sw
  · simp only [StateOK, coordAlong, Bool.false_eq_true, ite_false] at h hl h1 h2 ⊢
    have : ((tb + 1 : ℕ) : ℤ) ≤ tb₂ := by exact_mod_cast h2
    have : (ta : ℤ) ≤ ta₂ := by exact_mod_cast h1
    rw [gap_eq] at *; push_cast at *
    constructor <;> nlinarith [hl.1, hl.2, h.1, h.2]
  · simp only [StateOK, coordAlong, ite_true] at h hl h1 h2 ⊢
    have : ((ta + 1 : ℕ) : ℤ) ≤ ta₂ := by exact_mod_cast h1
    have : (tb : ℤ) ≤ tb₂ := by exact_mod_cast h2
    rw [gap_eq] at *; push_cast at *
    constructor <;> nlinarith [hl.1, hl.2, h.1, h.2]

/-- **Every switch cell of a compiled subtree lies in a known zone**: on the entry leg, or with
both coordinates in zones of the subtree's own ticks. -/
theorem compileL_cells_zone : ∀ (t : BTree) (par : Bool) (c : ℕ) (sw : Bool) (p : Pos)
    (acc ta tb : ℕ), StateOK sw p acc ta tb →
    ∀ o ∈ ((compileL t par c sw p acc ta tb).1.cells sw p acc).map Prod.fst,
      CellOK sw p ta tb (compileL t par c sw p acc ta tb).2.1
        (compileL t par c sw p acc ta tb).2.2 o
  | .leaf b, par, c, sw, p, acc, ta, tb, hs => by
    intro o ho
    by_cases hb : b = par
    · have e : compileL (.leaf b) par c sw p acc ta tb = (.leaf, ta, tb) := by
        unfold compileL; simp only [hb, ite_true]
      rw [e] at ho; simp [DTree.cells] at ho
    · have e : compileL (.leaf b) par c sw p acc ta tb =
          (.node c true (tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap)) .leaf .leaf,
            if sw then ta + 1 else ta, if sw then tb else tb + 1) := by
        unfold compileL; simp only [hb, ite_false]
      rw [e] at ho ⊢
      simp only [DTree.cells, List.append_nil, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ho
      subst ho
      exact node_cell_ok hs _ _ (fun h => by simp [h]) (fun h => by simp [h])
  | .br v lo hi, par, c, sw, p, acc, ta, tb, hs => by
    intro o ho
    -- all facts first, stated with the compiler's own terms
    have hl := head_lands hs
    dsimp only at hl
    have hsT := stateOK_turn hs
    have hcT := compileL_counters hi (!par) c (!sw)
      (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
      0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)
    have hzT := compileL_cells_zone hi (!par) c (!sw) _ 0 _ _ hsT
    have hsS := stateOK_stay hs hcT.1 hcT.2
    have hcS := compileL_counters lo par c sw p
      (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))
      (compileL hi (!par) c (!sw)
        (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
        0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).2.1
      (compileL hi (!par) c (!sw)
        (turnPos sw (adv sw p (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
        0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).2.2
    have hzS := compileL_cells_zone lo par c sw p _ _ _ hsS
    have hnode := node_cell_ok hs
      (compileL lo par c sw p
        (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))
        (compileL hi (!par) c (!sw)
          (turnPos sw (adv sw p
            (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
          0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).2.1
        (compileL hi (!par) c (!sw)
          (turnPos sw (adv sw p
            (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
          0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).2.2).2.1
      (compileL lo par c sw p
        (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))
        (compileL hi (!par) c (!sw)
          (turnPos sw (adv sw p
            (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
          0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).2.1
        (compileL hi (!par) c (!sw)
          (turnPos sw (adv sw p
            (acc + tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap))))
          0 (if sw then ta + 1 else ta) (if sw then tb else tb + 1)).2.2).2.2
      (fun h => by subst h; simp only [ite_true] at hcT hcS ⊢; omega)
      (fun h => by subst h; simp only [Bool.false_eq_true, ite_false] at hcT hcS ⊢; omega)
    unfold compileL at ho ⊢
    simp only at ho ⊢
    -- now replace the compiler's sub-results by plain variables, everywhere at once
    generalize tickD (coordAlong sw p acc) ((if sw then ta else tb) * gap) = d at *
    generalize compileL hi (!par) c (!sw) (turnPos sw (adv sw p (acc + d))) 0
      (if sw then ta + 1 else ta) (if sw then tb else tb + 1) = rT at *
    generalize compileL lo par c sw p (acc + d) rT.2.1 rT.2.2 = rS at *
    simp only [DTree.cells, List.map_cons, List.map_append, List.mem_cons, List.mem_append] at ho
    rcases ho with rfl | ho | ho
    · exact hnode
    · -- a cell of the turn subtree: inner for the parent
      right
      rcases hzT o ho with ⟨he, hz⟩ | ⟨ha, hb⟩
      · cases sw
        · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at he hz hcT hcS hl
          refine ⟨hz.mono le_rfl (by omega), ⟨tb, le_rfl, by omega, ?_⟩⟩
          rw [he, bC_turn_SE, adv_along_SE]; unfold Z
          constructor <;> linarith [hl.1, hl.2]
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at he hz hcT hcS hl
          refine ⟨⟨ta, le_rfl, by omega, ?_⟩, hz.mono le_rfl (by omega)⟩
          rw [he, aC_turn_SW, adv_along_SW]; unfold Z
          constructor <;> linarith [hl.1, hl.2]
      · cases sw
        · simp only [Bool.false_eq_true, ite_false] at hcT hcS ha hb
          exact ⟨ha.mono le_rfl (by omega), hb.mono (by omega) (by omega)⟩
        · simp only [ite_true] at hcT hcS ha hb
          exact ⟨ha.mono (by omega) (by omega), hb.mono le_rfl (by omega)⟩
    · -- a cell of the stay subtree: same entry leg, later ticks
      cases sw
      · simp only [Bool.false_eq_true, ite_false] at hcT hzS
        obtain ⟨h1, h2⟩ := hcT
        exact (hzS o ho).mono h1 (by omega) le_rfl le_rfl
      · simp only [ite_true] at hcT hzS
        obtain ⟨h1, h2⟩ := hcT
        exact (hzS o ho).mono (by omega) h2 le_rfl le_rfl

end Ant
