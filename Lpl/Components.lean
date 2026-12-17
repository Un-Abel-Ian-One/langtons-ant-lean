import Lpl.Program

/-!
# Checking a compiled program by its components, for every input at once

`Program.reads` needs a computed check for each input: `2ⁿ` route checks for `n` bits. Here the
check is of the layout's **components**, independently of the input. A route for any input is a
chain of components, one per stage: at stage `l < L` a node of level `l`, entered on one of its
merge roads and reading one bit, followed by the edge it leaves on (`nodeComp`); at stage `L` a
sink entered on one of its roads (`sinkComp`). The **catalogue** lists every component any input
can use; the layout's **objects** are the nodes (with their edges' turn cells) and the sinks.

`catalogueCheck` asks, for every component:

1. its own route check (`routeOK`), its own unused cells kept clear;
2. its cells belong to its object, and it ends where its successor starts;
3. every cell it visits avoids every other object (all switch cells counted black);
4. every cell it visits avoids the junk of every component of an earlier stage (components of the
   same stage are never on one route, so crossing edges need no check);
5. for a sink, no junk of any component and no cell of another object on its road;

and that the objects are disjoint and the program well formed. That is polynomially many checks.

**`Program.reads_all`**: if the catalogue check passes, then for **every** input the ant ends as
the head of the sink the program computes, on that head's whole road. The proof is an induction
over the stages, each component used as one gadget (`route_known_ext`).
-/

set_option linter.constructorNameAsVariable false

namespace Ant

/-! ## Unions -/

theorem mem_unionAll {cs : List (Finset Pos)} {q : Pos} : q ∈ unionAll cs ↔ ∃ c ∈ cs, q ∈ c := by
  induction cs with
  | nil => simp [unionAll]
  | cons c cs ih => simp [unionAll, ih]

namespace Program

/-! ## Components and the catalogue -/

/-- A component: its stage, its object, its pieces from its start head, its object's cells (with
the switch cell as the component reads it), and where it ends. -/
structure Comp where
  stage : ℕ
  obj : ℕ × ℕ
  Ps : List Piece
  h : Motion
  own : Finset Pos
  e : Motion
  isSink : Bool

/-- The component's own unused cells. -/
def Comp.F (c : Comp) : Finset Pos := c.own \ routeCells c.Ps c.h

/-- The junk a component leaves. -/
def Comp.past (c : Comp) : Past := routePast [] c.Ps c.h

/-- The target of edge `j` of channel `l`. -/
def tgtOf (p : Program) (l j : ℕ) : ℕ := ((p.srcs l).getD j (0, true, 0)).2.2

/-- The roads by which node `i` of level `l` can be entered. -/
def roadsIn (p : Program) : ℕ → ℕ → List ℕ
  | 0, i => if i = 0 then [0] else []
  | l + 1, i =>
    ((List.range (p.srcs l).length).filter fun j => p.tgtOf l j == i).map (p.roadOf l)

/-- Node `i` of level `l`, entered on road `k`, reading bit `b`, and the edge it leaves on. -/
def nodeComp (p : Program) (l i k : ℕ) (b : Bool) : Comp :=
  let j := 2 * i + if b then 0 else 1
  ⟨l, (l, i), nodeRoute k (mergeTime k) b ++ p.edge l j, p.frame l i * mergeEntry k,
    p.nodeObj l i b, p.frame (l + 1) (p.tgtOf l j) * mergeEntry (p.roadOf l j), false⟩

/-- Sink `i`, entered on road `k`. -/
def sinkComp (p : Program) (i k : ℕ) : Comp :=
  ⟨p.levels.length, (p.levels.length, i), sinkRoute k,
    p.frame p.levels.length i * mergeEntry k, sinkCells (p.frame p.levels.length i),
    sinkHead (p.frame p.levels.length i), true⟩

/-- Every component any input can use. -/
def catalogue (p : Program) : List Comp :=
  ((List.range p.levels.length).flatMap fun l => (List.range (p.width l)).flatMap fun i =>
      (p.roadsIn l i).flatMap fun k => [p.nodeComp l i k false, p.nodeComp l i k true]) ++
    (List.range p.sinks).flatMap fun i =>
      (p.roadsIn p.levels.length i).map fun k => p.sinkComp i k

/-- An object's cells with every switch cell black. -/
def objAll (p : Program) (o : ℕ × ℕ) : Finset Pos :=
  if o.1 < p.levels.length then p.nodeObj o.1 o.2 true
  else sinkCells (p.frame p.levels.length o.2)

/-! ## The checks -/

/-- The program is well formed: level 0 has a node, every edge's target exists, edge `2i` (bit 1)
and `2i + 1` (bit 0) of node `i` go where the program says, and no node has more than four
incoming edges. -/
def wellFormed (p : Program) : Bool :=
  (decide (0 < p.width 0) &&
    (List.range p.levels.length).all fun l => (List.range (p.width l)).all fun i =>
      [true, false].all fun b =>
        let j := 2 * i + if b then 0 else 1
        let succ := (p.levels.getD l []).getD i (0, 0)
        decide (j < (p.srcs l).length) &&
          decide (p.tgtOf l j = if b then succ.2 else succ.1) &&
          decide (p.tgtOf l j < p.width (l + 1))) &&
    -- every node after level 0, and every sink, has at most four incoming edges (one per merge
    -- road): a program with more needs join levels (`withJoins`, `Lpl/Joins.lean`)
    (List.range p.levels.length).all fun l => (List.range (p.width (l + 1))).all fun t =>
      decide ((p.roadsIn (l + 1) t).length ≤ 4)

/-- The checks of one component (`objs`: the objects with their cells and boxes; `junks`: every
component's stage and junk). -/
def compOK (objs : List ((ℕ × ℕ) × Finset Pos × Box)) (junks : List (ℕ × Past)) (c : Comp) :
    Bool :=
  routeOK [] c.F c.Ps c.h &&
    decide (routeCells c.Ps c.h ⊆ c.own) &&
    decide (routeEnd c.Ps c.h = c.e) &&
    (zoneList c.Ps c.h).all (fun q =>
      objs.all (fun o => o.1 == c.obj || notInB o.2.1 o.2.2 q) &&
        junks.all fun jd => !decide (jd.1 < c.stage) ||
          jd.2.all fun d => notInB d.2.1 d.2.2 (d.1.apply q)) &&
    (!c.isSink ||
      (junks.all (fun jd => jd.2.all fun d => decide (∀ x ∈ d.2.1, ¬ onRoad c.e (d.1⁻¹.apply x))) &&
        objs.all (fun o => o.1 == c.obj || decide (∀ x ∈ o.2.1, ¬ onRoad c.e x)) &&
        decide (∀ x ∈ c.F, ¬ onRoad c.e x)))

/-- **The catalogue check**: well formed, objects disjoint, every component passes `compOK`. -/
def catalogueCheck (p : Program) : Bool :=
  let objs := p.objKeys.map fun o => (o, p.objAll o, boxOf (p.objAll o))
  let junks := p.catalogue.map fun c => (c.stage, c.past)
  p.wellFormed &&
    p.objKeys.all (fun o₁ => p.objKeys.all fun o₂ =>
      o₁ == o₂ || decide (Disjoint (p.objAll o₁) (p.objAll o₂))) &&
    p.catalogue.all (compOK objs junks)

/-! ## Facts about objects and the catalogue -/

theorem mem_objKeys_node {p : Program} {l i : ℕ} (hl : l < p.levels.length) (hi : i < p.width l) :
    (l, i) ∈ p.objKeys := by
  simp only [objKeys, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inl ⟨l, hl, i, hi, rfl⟩

theorem mem_objKeys_sink {p : Program} {i : ℕ} (hi : i < p.sinks) :
    (p.levels.length, i) ∈ p.objKeys := by
  simp only [objKeys, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inr ⟨i, hi, rfl⟩

theorem objKeys_level {p : Program} {o : ℕ × ℕ} (ho : o ∈ p.objKeys) :
    o.1 ≤ p.levels.length := by
  simp only [objKeys, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at ho
  rcases ho with ⟨l, hl, i, -, rfl⟩ | ⟨i, -, rfl⟩
  · exact hl.le
  · exact le_rfl

theorem nodeObj_sub (p : Program) (l i : ℕ) (b : Bool) : p.nodeObj l i b ⊆ p.nodeObj l i true := by
  unfold nodeObj
  refine Finset.union_subset_union (Finset.union_subset_union
    (Finset.union_subset_union subset_rfl ?_) subset_rfl) subset_rfl
  cases b <;> simp

theorem objX_sub (p : Program) (xs : List Bool) (o : ℕ × ℕ) : p.objX xs o ⊆ p.objAll o := by
  unfold objX objAll
  split_ifs
  · exact nodeObj_sub p _ _ _
  · exact le_rfl

theorem mem_catalogue_node {p : Program} {l i k : ℕ} (b : Bool) (hl : l < p.levels.length)
    (hi : i < p.width l) (hk : k ∈ p.roadsIn l i) : p.nodeComp l i k b ∈ p.catalogue := by
  simp only [catalogue, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl ⟨l, hl, i, hi, k, hk, ?_⟩
  cases b <;> simp

theorem mem_catalogue_sink {p : Program} {i k : ℕ} (hi : i < p.sinks)
    (hk : k ∈ p.roadsIn p.levels.length i) : p.sinkComp i k ∈ p.catalogue := by
  simp only [catalogue, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inr ⟨i, hi, k, hk, rfl⟩

theorem stage_le {p : Program} {c : Comp} (hc : c ∈ p.catalogue) : c.stage ≤ p.levels.length := by
  simp only [catalogue, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hc
  rcases hc with ⟨l, hl, i, -, k, -, hc⟩ | ⟨i, -, k, -, rfl⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hl.le
    · rw [List.mem_singleton] at hc; subst hc; exact hl.le
  · exact le_rfl

/-! ## The composition -/

/-- What the catalogue check gives about one component. -/
structure CompFacts (p : Program) (c : Comp) : Prop where
  ok : routeOK [] c.F c.Ps c.h = true
  sub : routeCells c.Ps c.h ⊆ c.own
  fin : routeEnd c.Ps c.h = c.e
  objs : ∀ q ∈ zoneList c.Ps c.h, ∀ o ∈ p.objKeys, o ≠ c.obj → q ∉ p.objAll o
  junk : ∀ q ∈ zoneList c.Ps c.h, ∀ c' ∈ p.catalogue, c'.stage < c.stage → clear c'.past q
  road : c.isSink = true →
    (∀ c' ∈ p.catalogue, ∀ x, onRoad c.e x → clear c'.past x) ∧
      (∀ o ∈ p.objKeys, o ≠ c.obj → ∀ x ∈ p.objAll o, ¬ onRoad c.e x) ∧
      ∀ x ∈ c.F, ¬ onRoad c.e x

theorem compFacts {p : Program} (hc : p.catalogueCheck = true) {c : Comp} (hm : c ∈ p.catalogue) :
    CompFacts p c := by
  simp only [catalogueCheck, Bool.and_eq_true, List.all_eq_true] at hc
  have h := hc.2 c hm
  simp only [compOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨hok, hsub⟩, hfin⟩, hz⟩, hroad⟩ := h
  refine ⟨hok, hsub, hfin, fun q hq o ho hne => ?_, fun q hq c' hc' hlt => ?_, fun hs => ?_⟩
  · have := (hz q hq).1 (o, p.objAll o, boxOf (p.objAll o)) (List.mem_map_of_mem ho)
    rcases this with h1 | h1
    · exact absurd h1 hne
    · exact not_mem_of_notInB h1
  · have := (hz q hq).2 (c'.stage, c'.past) (List.mem_map_of_mem hc')
    rcases this with h1 | h1
    · omega
    · intro d hd
      have h2 := h1 d hd
      rw [routePast_boxed c'.Ps (P := []) (fun _ h => by cases h) c'.h d hd] at h2
      exact not_mem_of_notInB h2
  · rcases hroad with h1 | ⟨⟨h1, h2⟩, h3⟩
    · simp [hs] at h1
    refine ⟨fun c' hc' x hx d hd hmem => ?_, fun o ho hne x hx => ?_, h3⟩
    · have := h1 (c'.stage, c'.past) (List.mem_map_of_mem hc') d hd _ hmem
      rw [Motion.apply_inv_left] at this
      exact this hx
    · rcases h2 (o, p.objAll o, boxOf (p.objAll o)) (List.mem_map_of_mem ho) with h4 | h4
      · exact absurd h4 hne
      · exact h4 x hx

theorem objects_disjoint {p : Program} (hc : p.catalogueCheck = true) {o₁ o₂ : ℕ × ℕ}
    (h₁ : o₁ ∈ p.objKeys) (h₂ : o₂ ∈ p.objKeys) (hne : o₁ ≠ o₂) :
    Disjoint (p.objAll o₁) (p.objAll o₂) := by
  simp only [catalogueCheck, Bool.and_eq_true, List.all_eq_true] at hc
  have h := hc.1.2 o₁ h₁ o₂ h₂
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h hne
  · exact h

theorem wellFormed_facts {p : Program} (hc : p.catalogueCheck = true) :
    0 < p.width 0 ∧ ∀ l < p.levels.length, ∀ i < p.width l, ∀ b : Bool,
      let j := 2 * i + if b then 0 else 1
      j < (p.srcs l).length ∧
        p.tgtOf l j = (if b then ((p.levels.getD l []).getD i (0, 0)).2
          else ((p.levels.getD l []).getD i (0, 0)).1) ∧
        p.tgtOf l j < p.width (l + 1) := by
  simp only [catalogueCheck, wellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h0, hw⟩, -⟩, -⟩, -⟩ := hc
  refine ⟨h0, fun l hl i hi b => ?_⟩
  have := hw l hl i hi b (by cases b <;> simp)
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem width_last (p : Program) : p.width p.levels.length = p.sinks := by
  simp [width]

/-- **What the composition needs**: the program is well formed, its objects are disjoint, and every
component of the catalogue has its facts. The catalogue check gives it by computation
(`sound_of_check`); `Lpl/Assembly.lean` gives it for every well-formed program. -/
structure Sound (p : Program) : Prop where
  wf : 0 < p.width 0 ∧ ∀ l < p.levels.length, ∀ i < p.width l, ∀ b : Bool,
      let j := 2 * i + if b then 0 else 1
      j < (p.srcs l).length ∧
        p.tgtOf l j = (if b then ((p.levels.getD l []).getD i (0, 0)).2
          else ((p.levels.getD l []).getD i (0, 0)).1) ∧
        p.tgtOf l j < p.width (l + 1)
  disj : ∀ {o₁ o₂ : ℕ × ℕ}, o₁ ∈ p.objKeys → o₂ ∈ p.objKeys → o₁ ≠ o₂ →
    Disjoint (p.objAll o₁) (p.objAll o₂)
  comps : ∀ {c : Comp}, c ∈ p.catalogue → CompFacts p c

theorem sound_of_check {p : Program} (hc : p.catalogueCheck = true) : p.Sound :=
  ⟨wellFormed_facts hc, objects_disjoint hc, compFacts hc⟩

/-- **The induction over stages.** Components are introduced as opaque names, with only the
equations needed: unfolding one would make Lean compute the merge's trail. -/
theorem stages (p : Program) (hS : p.Sound) (xs : List Bool) :
    ∀ (m l i k : ℕ) (Done : List Comp) (R : Finset Pos) (s : State),
    l + m = p.levels.length → i < p.width l → k ∈ p.roadsIn l i →
    (∀ c ∈ Done, c ∈ p.catalogue ∧ c.stage < l) →
    (∀ q ∈ R, ∃ o ∈ p.objKeys, o ≠ (l, i) ∧ q ∈ p.objX xs o) →
    (∀ o ∈ p.objKeys, l < o.1 → p.objX xs o ⊆ R) →
    Known (fun q => ∀ c ∈ Done, clear c.past q)
      ((seed.move (p.frame l i * mergeEntry k)).addBlack (p.objX xs (l, i) ∪ R)) s →
    Known (onRoad (sinkHead (p.frame p.levels.length (p.evalFrom xs m l i))))
      (seed.move (sinkHead (p.frame p.levels.length (p.evalFrom xs m l i))))
      (run (routeTime (p.routeFrom xs m l i k)) s) := by
  intro m
  induction m with
  | zero =>
    intro l i k Done R s hl hi hk hDone hR1 _ hs
    simp only [add_zero] at hl
    subst hl
    rw [width_last] at hi
    obtain ⟨c, hcdef⟩ : ∃ c, c = p.sinkComp i k := ⟨_, rfl⟩
    have hm : c ∈ p.catalogue := hcdef ▸ mem_catalogue_sink hi hk
    have hf := hS.comps hm
    have hown : p.objX xs (p.levels.length, i) = c.own := by
      rw [hcdef]; simp [objX, sinkComp]
    have hstage : c.stage = p.levels.length := by rw [hcdef]; rfl
    have hobj : c.obj = (p.levels.length, i) := by rw [hcdef]; rfl
    have hroute : p.routeFrom xs 0 p.levels.length i k = c.Ps := by rw [hcdef]; rfl
    have hh : c.h = p.frame p.levels.length i * mergeEntry k := by rw [hcdef]; rfl
    have hce : c.e = sinkHead (p.frame p.levels.length (p.evalFrom xs 0 p.levels.length i)) := by
      rw [hcdef]; rfl
    have hsink : c.isSink = true := by rw [hcdef]; rfl
    have hcF : c.F = c.own \ routeCells c.Ps c.h := rfl
    have hsplit : p.objX xs (p.levels.length, i) ∪ R = routeCells c.Ps c.h ∪ c.F ∪ R := by
      rw [hown, hcF, Finset.union_sdiff_of_subset hf.sub]
    rw [hsplit, ← hh] at hs
    have h1 := route_known_ext c.Ps (P := []) (fun _ h => by cases h) hf.ok
      (W := fun q => ∀ c ∈ Done, clear c.past q) (E := R)
      (routeZone_of_list (Q := fun q => (∀ c ∈ Done, clear c.past q) ∧ q ∉ R) _ _ fun q hq =>
        ⟨fun c' hc' => hf.junk q hq c' (hDone c' hc').1 (hstage ▸ (hDone c' hc').2),
        fun hR => by
          obtain ⟨o, ho, hne, hq'⟩ := hR1 q hR
          exact hf.objs q hq o ho (hobj ▸ hne) (objX_sub p xs o hq')⟩)
      (hs.mono fun q hq => hq.1)
    rw [hf.fin] at h1
    obtain ⟨hr1, hr2, hr3⟩ := hf.road hsink
    rw [hroute, ← hce]
    refine ⟨h1.pos, h1.heading, fun q hq => ?_⟩
    have hcl : (∀ c ∈ Done, clear c.past q) ∧ clear (routePast [] c.Ps c.h) q :=
      ⟨fun c' hc' => hr1 c' (hDone c' hc').1 q hq, hr1 c hm q hq⟩
    have e := h1.agree q hcl
    rw [add_zero] at e ⊢
    rw [e, color_addBlack]
    have hnF : q ∉ c.F ∪ R := by
      rw [Finset.mem_union, not_or]
      refine ⟨fun h => hr3 q h hq, fun hR => ?_⟩
      obtain ⟨o, ho, hne, hq'⟩ := hR1 q hR
      exact hr2 o ho (hobj ▸ hne) q (objX_sub p xs o hq') hq
    simp [hnF]
  | succ m ih =>
    intro l i k Done R s hl hi hk hDone hR1 hR2 hs
    have hlL : l < p.levels.length := by omega
    set b := p.bitAt xs l i with hbdef
    obtain ⟨hwf0, hw⟩ := hS.wf
    obtain ⟨hj, htgt, ht⟩ := hw l hlL i hi b
    obtain ⟨j, hjdef⟩ : ∃ j, j = 2 * i + if b then 0 else 1 := ⟨_, rfl⟩
    rw [← hjdef] at hj htgt ht
    obtain ⟨t, htdef⟩ : ∃ t, t = p.tgtOf l j := ⟨_, rfl⟩
    rw [← htdef] at htgt ht
    obtain ⟨c, hcdef⟩ : ∃ c, c = p.nodeComp l i k b := ⟨_, rfl⟩
    have hm : c ∈ p.catalogue := hcdef ▸ mem_catalogue_node b hlL hi hk
    have hf := hS.comps hm
    have hown : p.objX xs (l, i) = c.own := by
      rw [hcdef]; simp only [objX, hlL, ↓reduceIte]; rfl
    have hstage : c.stage = l := by rw [hcdef]; rfl
    have hobj : c.obj = (l, i) := by rw [hcdef]; rfl
    have hh : c.h = p.frame l i * mergeEntry k := by rw [hcdef]; rfl
    have hce : c.e = p.frame (l + 1) t * mergeEntry (p.roadOf l j) := by
      rw [hcdef, htdef, hjdef]; rfl
    have hroute : p.routeFrom xs (m + 1) l i k =
        c.Ps ++ p.routeFrom xs m (l + 1) t (p.roadOf l j) := by
      rw [hcdef, htdef, hjdef]; rfl
    have hcF : c.F = c.own \ routeCells c.Ps c.h := rfl
    have hsplit : p.objX xs (l, i) ∪ R = routeCells c.Ps c.h ∪ c.F ∪ R := by
      rw [hown, hcF, Finset.union_sdiff_of_subset hf.sub]
    rw [hsplit, ← hh] at hs
    have h1 := route_known_ext c.Ps (P := []) (fun _ h => by cases h) hf.ok
      (W := fun q => ∀ c ∈ Done, clear c.past q) (E := R)
      (routeZone_of_list (Q := fun q => (∀ c ∈ Done, clear c.past q) ∧ q ∉ R) _ _ fun q hq =>
        ⟨fun c' hc' => hf.junk q hq c' (hDone c' hc').1 (hstage ▸ (hDone c' hc').2),
        fun hR => by
          obtain ⟨o, ho, hne, hq'⟩ := hR1 q hR
          exact hf.objs q hq o ho (hobj ▸ hne) (objX_sub p xs o hq')⟩)
      (hs.mono fun q hq => hq.1)
    rw [hf.fin, hce] at h1
    -- the next stage
    have hk' : p.roadOf l j ∈ p.roadsIn (l + 1) t := by
      simp only [roadsIn, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨j, ⟨hj, htdef.symm⟩, rfl⟩
    have hnext : (l + 1, t) ∈ p.objKeys := by
      by_cases hl1 : l + 1 < p.levels.length
      · exact mem_objKeys_node hl1 ht
      · have e1 : l + 1 = p.levels.length := by omega
        rw [e1] at ht ⊢
        rw [width_last] at ht
        exact mem_objKeys_sink ht
    have hsubR : p.objX xs (l + 1, t) ⊆ c.F ∪ R :=
      (hR2 _ hnext (by simp)).trans Finset.subset_union_right
    have hU : c.F ∪ R = p.objX xs (l + 1, t) ∪ ((c.F ∪ R) \ p.objX xs (l + 1, t)) :=
      (Finset.union_sdiff_of_subset hsubR).symm
    rw [hU] at h1
    have heval : p.evalFrom xs (m + 1) l i = p.evalFrom xs m (l + 1) t := by
      simp only [evalFrom]; rw [htgt]
    rw [hroute, heval, routeTime_append, run_add]
    refine ih (l + 1) t (p.roadOf l j) (c :: Done) _ _ (by omega) ht hk'
      (fun c' hc' => ?_) (fun q hq => ?_) (fun o ho hlt => ?_)
      (h1.mono fun q hq => ?_)
    · rcases List.mem_cons.1 hc' with rfl | hc'
      · exact ⟨hm, by omega⟩
      · exact ⟨(hDone c' hc').1, by have := (hDone c' hc').2; omega⟩
    · rw [Finset.mem_sdiff, Finset.mem_union] at hq
      obtain ⟨hq1 | hq1, hq2⟩ := hq
      · refine ⟨(l, i), mem_objKeys_node hlL hi, fun h => by injection h with h1; omega, ?_⟩
        rw [hcF, Finset.mem_sdiff] at hq1
        rw [hown]; exact hq1.1
      · obtain ⟨o, ho, hne, hq'⟩ := hR1 q hq1
        exact ⟨o, ho, fun he => hq2 (he ▸ hq'), hq'⟩
    · have h3 : p.objX xs o ⊆ R := hR2 o ho (by omega)
      intro q hq
      rw [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨Or.inr (h3 hq), fun hq' => ?_⟩
      have hne : o ≠ (l + 1, t) := by rintro rfl; simp at hlt
      exact Finset.disjoint_left.1 (hS.disj ho hnext hne)
        (objX_sub p xs o hq) (objX_sub p xs _ hq')
    · exact ⟨fun c' hc' => hq c' (List.mem_cons_of_mem _ hc'), hq c List.mem_cons_self⟩

/-- **The ant runs the program, for every input**, if the catalogue check passes: it ends as the
head of the sink `p.eval xs`, on that head's whole road. -/
theorem reads_sound (p : Program) (hS : p.Sound) (xs : List Bool) :
    Known (onRoad (p.outHead xs)) (seed.move (p.outHead xs))
      (run (routeTime (p.route xs)) (p.start xs)) := by
  have h0 := hS.wf.1
  have hkey : ((0 : ℕ), (0 : ℕ)) ∈ p.objKeys := by
    by_cases hL : 0 < p.levels.length
    · exact mem_objKeys_node hL h0
    · have : p.levels.length = 0 := by omega
      have h0' := h0
      simp only [width, this, lt_irrefl, ↓reduceIte] at h0'
      have := mem_objKeys_sink (p := p) h0'
      rwa [show p.levels.length = 0 by omega] at this
  set U := unionAll (p.chunks xs)
  have hU : U = p.objX xs (0, 0) ∪ (U \ p.objX xs (0, 0)) := by
    refine (Finset.union_sdiff_of_subset fun q hq => ?_).symm
    exact mem_unionAll.2 ⟨_, List.mem_map_of_mem hkey, hq⟩
  have hs : Known (fun q => ∀ c ∈ ([] : List Comp), clear c.past q)
      ((seed.move (p.frame 0 0 * mergeEntry 0)).addBlack
        (p.objX xs (0, 0) ∪ (U \ p.objX xs (0, 0)))) (p.start xs) := by
    rw [← hU]
    exact (ShiftedCopy.refl _ _).mono fun _ _ => trivial
  have h := stages p hS xs p.levels.length 0 0 0 [] (U \ p.objX xs (0, 0)) (p.start xs) (by simp) h0
    (by simp [roadsIn]) (fun c hc => by cases hc)
    (fun q hq => by
      rw [Finset.mem_sdiff] at hq
      obtain ⟨c, hc', hqc⟩ := mem_unionAll.1 hq.1
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hc'
      exact ⟨o, ho, fun he => hq.2 (he ▸ hqc), hqc⟩)
    (fun o ho hlt q hq => by
      rw [Finset.mem_sdiff]
      refine ⟨mem_unionAll.2 ⟨_, List.mem_map_of_mem ho, hq⟩, fun hq' => ?_⟩
      have hne : o ≠ (0, 0) := by rintro rfl; simp at hlt
      exact Finset.disjoint_left.1 (hS.disj ho hkey hne)
        (objX_sub p xs o hq) (objX_sub p xs _ hq'))
    hs
  simpa [outHead, eval, route, startHead] using h

/-- **And it runs away on a highway.** -/
theorem highway_sound (p : Program) (hS : p.Sound) (xs : List Bool) :
    IsHighway (run (routeTime (p.route xs)) (p.start xs)) 0 104 := by
  have hk := reads_sound p hS xs
  have hk' : Known (onRoad (p.outHead xs)) ((seed.move (p.outHead xs)).addBlack ∅)
      (run (routeTime (p.route xs)) (p.start xs)) := by
    rw [State.addBlack_empty]; exact hk
  exact Known.highway hk' (fun _ => Finset.notMem_empty _) (onRoad_road _)

/-- **The ant runs the program, for every input**, if the catalogue check passes: it ends as the
head of the sink `p.eval xs`, on that head's whole road. -/
theorem reads_all (p : Program) (hc : p.catalogueCheck = true) (xs : List Bool) :
    Known (onRoad (p.outHead xs)) (seed.move (p.outHead xs))
      (run (routeTime (p.route xs)) (p.start xs)) :=
  reads_sound p (sound_of_check hc) xs

/-- **And it runs away on a highway.** -/
theorem highway_all (p : Program) (hc : p.catalogueCheck = true) (xs : List Bool) :
    IsHighway (run (routeTime (p.route xs)) (p.start xs)) 0 104 :=
  highway_sound p (sound_of_check hc) xs

end Program

end Ant
