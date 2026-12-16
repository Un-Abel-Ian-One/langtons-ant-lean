import Lpl.Components

/-!
# Each piece's model run once: the piece table

The catalogue check replays the same few models again and again: every right turn is the same
7,811-step run, every merge on road 0 the same 7,096-step run, and each is needed several times
per component (for its route check, its visited cells and its junk). A **piece table** holds, for
each distinct piece, its model's visited cells and its junk, computed once; the table versions of
the checks (`routeOKT`, `zoneListT`, `routePastT`, `catalogueCheckT`) look them up.

The table is built from the pieces themselves (`pieceTable`), so a lookup is the value it stands
for (`tTraj_eq`, `tJunk_eq`), and each table version **equals** the original check
(`catalogueCheckT_eq`): nothing new needs trusting, and only the computation is shorter.

**Piece pairs** (`catalogueCheckP`): most of the remaining time went into comparing every cell a
component visits with every earlier component's junk and every other object. Now each **piece**
of a component gets one box for the cells it visits (`lbox`), each earlier junk set and each
object **part** (a trail, a node's turn cells, an edge's turn cells) one box (`boxMap`), all in
lane and along (`diag`), where roads and trails are thin; a cell is compared only with the sets
whose box meets its piece's box (`boxesMeet`). **`catalogueCheck_of_P`**: if this check passes,
so does the catalogue check.
-/

namespace Ant

/-- For each piece: its model's visited cells and its junk. -/
abbrev PieceTable := List (Piece × List Pos × Finset Pos)

/-- The table of a list of pieces (give it without repetitions: every entry is computed). -/
def pieceTable (Gs : List Piece) : PieceTable :=
  Gs.map fun G => (G, traj G.model G.time, G.junk)

/-- A piece's visited cells, from the table (computed if missing). -/
def tTraj (T : PieceTable) (G : Piece) : List Pos :=
  match T.find? (fun e => e.1 == G) with
  | some e => e.2.1
  | none => traj G.model G.time

/-- A piece's junk, from the table (computed if missing). -/
def tJunk (T : PieceTable) (G : Piece) : Finset Pos :=
  match T.find? (fun e => e.1 == G) with
  | some e => e.2.2
  | none => G.junk

theorem find_pieceTable {Gs : List Piece} {G : Piece} {e : Piece × List Pos × Finset Pos}
    (h : (pieceTable Gs).find? (fun e => e.1 == G) = some e) :
    e = (G, traj G.model G.time, G.junk) := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [pieceTable, List.mem_map] at hm
  obtain ⟨G', -, rfl⟩ := hm
  simp only [beq_iff_eq] at hp
  rw [hp]

theorem tTraj_eq (Gs : List Piece) (G : Piece) :
    tTraj (pieceTable Gs) G = traj G.model G.time := by
  unfold tTraj
  split
  · next e h => rw [find_pieceTable h]
  · rfl

theorem tJunk_eq (Gs : List Piece) (G : Piece) : tJunk (pieceTable Gs) G = G.junk := by
  unfold tJunk
  split
  · next e h => rw [find_pieceTable h]
  · rfl

/-! ## The checks, with the table -/

/-- `routeOK`, with the table. -/
def routeOKT (T : PieceTable) (P : Past) (F : Finset Pos) : List Piece → Motion → Bool
  | [], _ => true
  | G :: Gs, h =>
    let g := h * G.start⁻¹
    let E := routeCells Gs (g * G.out) ∪ F
    let J := tJunk T G
    G.valid &&
      (tTraj T G).all (fun q =>
        let p := g.apply q
        P.all (fun d => notInB d.2.1 d.2.2 (d.1.apply p)) && decide (p ∉ E)) &&
      routeOKT T ((g⁻¹, J, boxOf J) :: P) F Gs (g * G.out)

theorem routeOKT_eq (L : List Piece) (P : Past) (F : Finset Pos) (Gs : List Piece) (h : Motion) :
    routeOKT (pieceTable L) P F Gs h = routeOK P F Gs h := by
  induction Gs generalizing P h with
  | nil => rfl
  | cons G Gs ih => simp only [routeOKT, routeOK, tTraj_eq, tJunk_eq, ih]

/-- `zoneList`, with the table. -/
def zoneListT (T : PieceTable) : List Piece → Motion → List Pos
  | [], _ => []
  | G :: Gs, h => (tTraj T G).map (h * G.start⁻¹).apply ++ zoneListT T Gs (h * G.start⁻¹ * G.out)

theorem zoneListT_eq (L Gs : List Piece) (h : Motion) :
    zoneListT (pieceTable L) Gs h = zoneList Gs h := by
  induction Gs generalizing h with
  | nil => rfl
  | cons G Gs ih => simp only [zoneListT, zoneList, tTraj_eq, ih]

/-- `routePast`, with the table. -/
def routePastT (T : PieceTable) : Past → List Piece → Motion → Past
  | P, [], _ => P
  | P, G :: Gs, h => routePastT T (((h * G.start⁻¹)⁻¹, tJunk T G, boxOf (tJunk T G)) :: P) Gs
      (h * G.start⁻¹ * G.out)

theorem routePastT_eq (L : List Piece) (P : Past) (Gs : List Piece) (h : Motion) :
    routePastT (pieceTable L) P Gs h = routePast P Gs h := by
  induction Gs generalizing P h with
  | nil => rfl
  | cons G Gs ih => simp only [routePastT, routePast, tJunk_eq, ih]

namespace Program

/-- `compOK`, with the table. -/
def compOKT (T : PieceTable) (objs : List ((ℕ × ℕ) × Finset Pos × Box)) (junks : List (ℕ × Past))
    (c : Comp) : Bool :=
  routeOKT T [] c.F c.Ps c.h &&
    decide (routeCells c.Ps c.h ⊆ c.own) &&
    decide (routeEnd c.Ps c.h = c.e) &&
    (zoneListT T c.Ps c.h).all (fun q =>
      objs.all (fun o => o.1 == c.obj || notInB o.2.1 o.2.2 q) &&
        junks.all fun jd => !decide (jd.1 < c.stage) ||
          jd.2.all fun d => notInB d.2.1 d.2.2 (d.1.apply q)) &&
    (!c.isSink ||
      (junks.all (fun jd => jd.2.all fun d => decide (∀ x ∈ d.2.1, ¬ onRoad c.e (d.1⁻¹.apply x))) &&
        objs.all (fun o => o.1 == c.obj || decide (∀ x ∈ o.2.1, ¬ onRoad c.e x)) &&
        decide (∀ x ∈ c.F, ¬ onRoad c.e x)))

theorem compOKT_eq (L : List Piece) (objs : List ((ℕ × ℕ) × Finset Pos × Box))
    (junks : List (ℕ × Past)) (c : Comp) :
    compOKT (pieceTable L) objs junks c = compOK objs junks c := by
  simp only [compOKT, compOK, routeOKT_eq, zoneListT_eq]

theorem compOKT_fun (L : List Piece) (objs : List ((ℕ × ℕ) × Finset Pos × Box))
    (junks : List (ℕ × Past)) : compOKT (pieceTable L) objs junks = compOK objs junks :=
  funext (compOKT_eq L objs junks)

/-- **The catalogue check, with each distinct piece's model run once.** -/
def catalogueCheckT (p : Program) : Bool :=
  let T := pieceTable (p.catalogue.flatMap (·.Ps)).dedup
  let objs := p.objKeys.map fun o => (o, p.objAll o, boxOf (p.objAll o))
  let junks := p.catalogue.map fun c => (c.stage, routePastT T [] c.Ps c.h)
  p.wellFormed &&
    p.objKeys.all (fun o₁ => p.objKeys.all fun o₂ =>
      o₁ == o₂ || decide (Disjoint (p.objAll o₁) (p.objAll o₂))) &&
    p.catalogue.all (compOKT T objs junks)

/-- **It is the catalogue check.** -/
theorem catalogueCheckT_eq (p : Program) : p.catalogueCheckT = p.catalogueCheck := by
  simp only [catalogueCheckT, catalogueCheck, routePastT_eq, compOKT_fun, Comp.past]

/-! ## Component pairs -/

/-- The smallest box (no cells). -/
def bot4 : Box := (⊥, ⊥, ⊥, ⊥)

/-- A cell's own box. -/
def pointBox (p : Pos) : Box :=
  ((p.1 : WithBot ℤ), ((-p.1 : ℤ) : WithBot ℤ), (p.2 : WithBot ℤ), ((-p.2 : ℤ) : WithBot ℤ))

/-- The box around two boxes. -/
def join (a b : Box) : Box :=
  (max a.1 b.1, max a.2.1 b.2.1, max a.2.2.1 b.2.2.1, max a.2.2.2 b.2.2.2)

/-- The box of a list of cells. -/
def lbox (l : List Pos) : Box := l.foldr (fun p b => join (pointBox p) b) bot4

/-- Lane and along: `(x + y, x - y)`. Roads, trails and edges run along lanes, so their boxes in
these coordinates are thin, where boxes in `x, y` would be squares around them. -/
def diag (p : Pos) : Pos := (p.1 + p.2, p.1 - p.2)

/-- The box of the images of a set of cells under `f` (without forming the image set). -/
def boxMap (J : Finset Pos) (f : Pos → Pos) : Box :=
  (J.sup fun x => ((f x).1 : WithBot ℤ), J.sup fun x => ((-(f x).1 : ℤ) : WithBot ℤ),
    J.sup fun x => ((f x).2 : WithBot ℤ), J.sup fun x => ((-(f x).2 : ℤ) : WithBot ℤ))

/-- Two boxes meet (a common cell is possible). -/
def boxesMeet (a b : Box) : Bool :=
  decide ((0 : WithBot ℤ) ≤ a.1 + b.2.1) && decide ((0 : WithBot ℤ) ≤ b.1 + a.2.1) &&
    decide ((0 : WithBot ℤ) ≤ a.2.2.1 + b.2.2.2) && decide ((0 : WithBot ℤ) ≤ b.2.2.1 + a.2.2.2)

theorem inBox_iff (b : Box) (p : Pos) : inBox b p = true ↔
    (p.1 : WithBot ℤ) ≤ b.1 ∧ ((-p.1 : ℤ) : WithBot ℤ) ≤ b.2.1 ∧ (p.2 : WithBot ℤ) ≤ b.2.2.1 ∧
      ((-p.2 : ℤ) : WithBot ℤ) ≤ b.2.2.2 := by
  simp only [inBox, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem inBox_join_left {a b : Box} {p : Pos} (h : inBox a p = true) :
    inBox (join a b) p = true := by
  rw [inBox_iff] at h ⊢
  exact ⟨le_max_of_le_left h.1, le_max_of_le_left h.2.1, le_max_of_le_left h.2.2.1,
    le_max_of_le_left h.2.2.2⟩

theorem inBox_join_right {a b : Box} {p : Pos} (h : inBox b p = true) :
    inBox (join a b) p = true := by
  rw [inBox_iff] at h ⊢
  exact ⟨le_max_of_le_right h.1, le_max_of_le_right h.2.1, le_max_of_le_right h.2.2.1,
    le_max_of_le_right h.2.2.2⟩

theorem inBox_lbox {l : List Pos} {p : Pos} (h : p ∈ l) : inBox (lbox l) p = true := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact inBox_join_left (by rw [inBox_iff]; simp [pointBox])
    · exact inBox_join_right (ih h)

theorem inBox_boxMap {J : Finset Pos} {f : Pos → Pos} {x : Pos} (h : x ∈ J) :
    inBox (boxMap J f) (f x) = true := by
  rw [inBox_iff]
  exact ⟨Finset.le_sup (f := fun x => ((f x).1 : WithBot ℤ)) h,
    Finset.le_sup (f := fun x => ((-(f x).1 : ℤ) : WithBot ℤ)) h,
    Finset.le_sup (f := fun x => ((f x).2 : WithBot ℤ)) h,
    Finset.le_sup (f := fun x => ((-(f x).2 : ℤ) : WithBot ℤ)) h⟩

/-- `p ∉ D`, looked up only inside `D`'s box in lane and along. -/
def notInD (D : Finset Pos) (b : Box) (p : Pos) : Bool := !inBox b (diag p) || decide (p ∉ D)

theorem not_mem_of_notInD {D : Finset Pos} {p : Pos} (h : notInD D (boxMap D diag) p = true) :
    p ∉ D := by
  intro hp
  simp only [notInD, inBox_boxMap hp, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact h hp

theorem zero_le_add_of {x : ℤ} {a b : WithBot ℤ} (ha : (x : WithBot ℤ) ≤ a)
    (hb : ((-x : ℤ) : WithBot ℤ) ≤ b) : (0 : WithBot ℤ) ≤ a + b := by
  have := add_le_add ha hb
  rwa [← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero] at this

/-- **Boxes sharing a cell meet.** -/
theorem boxesMeet_of {a b : Box} {p : Pos} (ha : inBox a p = true) (hb : inBox b p = true) :
    boxesMeet a b = true := by
  rw [inBox_iff] at ha hb
  simp only [boxesMeet, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨zero_le_add_of ha.1 hb.2.1, zero_le_add_of hb.1 ha.2.1⟩,
    zero_le_add_of ha.2.2.1 hb.2.2.2⟩, zero_le_add_of hb.2.2.1 ha.2.2.2⟩

/-! ## Object parts -/

/-- A node's cells, in parts: its trail, its turn cells, its switch cell, each edge's turn cells. -/
def nodeParts (p : Program) (l i : ℕ) : List (Finset Pos) :=
  let g := p.frame l i
  [trail.image g.apply,
    {(g * mergeExit).apply cellR, (g * mergeExit * gR * fwd 20).apply cellR,
      (g * mergeExit * gR * fwd 20 * gR * fwd 30).apply cellR, (nodeSwitchFrame g).apply (wCell 8)},
    {nodeSwitch g},
    routeCells (p.edge l (2 * i)) (p.srcHead l (2 * i)),
    routeCells (p.edge l (2 * i + 1)) (p.srcHead l (2 * i + 1))]

/-- A sink's cells, in parts: its trail and its turn cells. -/
def sinkParts (g : Motion) : List (Finset Pos) :=
  [trail.image g.apply, {(g * mergeExit).apply cellR, (g * mergeExit * gR * fwd 20).apply cellR}]

def objParts (p : Program) (o : ℕ × ℕ) : List (Finset Pos) :=
  if o.1 < p.levels.length then p.nodeParts o.1 o.2 else sinkParts (p.frame p.levels.length o.2)

theorem objAll_eq (p : Program) (o : ℕ × ℕ) : p.objAll o = unionAll (p.objParts o) := by
  unfold objAll objParts
  split_ifs
  · simp only [nodeObj, nodeParts, nodeCells, unionAll, ↓reduceIte, Finset.union_empty,
      Finset.union_assoc]
  · simp only [sinkCells, sinkParts, unionAll, Finset.union_empty]

/-! ## Piece pairs -/

/-- The cells each piece of a route visits, piece by piece. -/
def zonePiecesT (T : PieceTable) : List Piece → Motion → List (List Pos)
  | [], _ => []
  | G :: Gs, h => (tTraj T G).map (h * G.start⁻¹).apply :: zonePiecesT T Gs (h * G.start⁻¹ * G.out)

theorem mem_zonePieces (L Gs : List Piece) (h : Motion) {q : Pos} (hq : q ∈ zoneList Gs h) :
    ∃ zl ∈ zonePiecesT (pieceTable L) Gs h, q ∈ zl := by
  induction Gs generalizing h with
  | nil => cases hq
  | cons G Gs ih =>
    simp only [zoneList, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ⟨_, List.mem_cons_self, by rw [tTraj_eq]; exact hq⟩
    · obtain ⟨zl, hzl, hq'⟩ := ih _ hq
      exact ⟨zl, List.mem_cons_of_mem _ hzl, hq'⟩

/-- An earlier junk set: its component's stage, the set in its frame with its box there, and its
box placed (all boxes in lane and along). -/
abbrev Entry := ℕ × (Motion × Finset Pos × Box) × Box

def entryOf (st : ℕ) (d : Motion × Finset Pos × Box) : Entry :=
  (st, (d.1, d.2.1, boxMap d.2.1 diag), boxMap d.2.1 fun x => diag (d.1⁻¹.apply x))

/-- `compOK`, with the table and piece pairs (`parts`: every object part with its key and box;
`entries`: every component's junk sets; `pasts`: every component's stage and junk). -/
def compOKP (T : PieceTable) (parts : List ((ℕ × ℕ) × Finset Pos × Box)) (entries : List Entry)
    (pasts : List (ℕ × Past)) (objs : List ((ℕ × ℕ) × Finset Pos × Box)) (c : Comp) : Bool :=
  routeOKT T [] c.F c.Ps c.h &&
    decide (routeCells c.Ps c.h ⊆ c.own) &&
    decide (routeEnd c.Ps c.h = c.e) &&
    (zonePiecesT T c.Ps c.h).all (fun zl =>
      let zb := lbox (zl.map diag)
      let os := parts.filter fun o => o.1 != c.obj && boxesMeet zb o.2.2
      let es := entries.filter fun e => decide (e.1 < c.stage) && boxesMeet zb e.2.2
      zl.all fun q => os.all (fun o => notInD o.2.1 o.2.2 q) &&
        es.all fun e => notInD e.2.1.2.1 e.2.1.2.2 (e.2.1.1.apply q)) &&
    (!c.isSink ||
      (pasts.all (fun jd => jd.2.all fun d => decide (∀ x ∈ d.2.1, ¬ onRoad c.e (d.1⁻¹.apply x))) &&
        objs.all (fun o => o.1 == c.obj || decide (∀ x ∈ o.2.1, ¬ onRoad c.e x)) &&
        decide (∀ x ∈ c.F, ¬ onRoad c.e x)))

/-- **The catalogue check with the table and piece pairs.** -/
def catalogueCheckP (p : Program) : Bool :=
  let T := pieceTable (p.catalogue.flatMap (·.Ps)).dedup
  let objs := p.objKeys.map fun o => (o, p.objAll o, boxOf (p.objAll o))
  let parts := p.objKeys.flatMap fun o => (p.objParts o).map fun s => (o, s, boxMap s diag)
  let pasts := p.catalogue.map fun c => (c.stage, routePastT T [] c.Ps c.h)
  let entries := pasts.flatMap fun jd => jd.2.map (entryOf jd.1)
  p.wellFormed &&
    p.objKeys.all (fun o₁ => p.objKeys.all fun o₂ =>
      o₁ == o₂ || decide (Disjoint (p.objAll o₁) (p.objAll o₂))) &&
    p.catalogue.all (compOKP T parts entries pasts objs)

/-- A cell outside a set's box is not in the set; inside, the check looked. -/
theorem not_mem_of_pair {s : Finset Pos} {f : Pos → Pos} {zb : Box} {q : Pos}
    (hzb : inBox zb (f q) = true) (hpair : boxesMeet zb (boxMap s f) = true → q ∉ s) :
    q ∉ s := by
  intro hq
  exact hpair (boxesMeet_of hzb (inBox_boxMap hq)) hq

theorem compOK_of_P (p : Program) (c : Comp)
    (h : compOKP (pieceTable (p.catalogue.flatMap (·.Ps)).dedup)
      (p.objKeys.flatMap fun o => (p.objParts o).map fun s => (o, s, boxMap s diag))
      ((p.catalogue.map fun c => (c.stage,
          routePastT (pieceTable (p.catalogue.flatMap (·.Ps)).dedup) [] c.Ps c.h)).flatMap
        fun jd => jd.2.map (entryOf jd.1))
      (p.catalogue.map fun c => (c.stage,
          routePastT (pieceTable (p.catalogue.flatMap (·.Ps)).dedup) [] c.Ps c.h))
      (p.objKeys.map fun o => (o, p.objAll o, boxOf (p.objAll o))) c = true) :
    compOK (p.objKeys.map fun o => (o, p.objAll o, boxOf (p.objAll o)))
      (p.catalogue.map fun c => (c.stage, c.past)) c = true := by
  set L := (p.catalogue.flatMap (·.Ps)).dedup
  simp only [compOKP, compOK, Bool.and_eq_true, List.all_eq_true, routeOKT_eq, routePastT_eq,
    Comp.past] at h ⊢
  obtain ⟨⟨⟨⟨hok, hsub⟩, hfin⟩, hz⟩, hsink⟩ := h
  refine ⟨⟨⟨⟨hok, hsub⟩, hfin⟩, fun q hq => ?_⟩, hsink⟩
  obtain ⟨zl, hzl, hqz⟩ := mem_zonePieces L _ _ hq
  have hpt := hz zl hzl q hqz
  simp only [Bool.and_eq_true, List.mem_filter] at hpt
  have hzb : inBox (lbox (zl.map diag)) (diag q) = true := inBox_lbox (List.mem_map_of_mem hqz)
  refine ⟨fun o ho => ?_, fun jd hjd => ?_⟩
  · -- other objects
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
    simp only [Bool.or_eq_true, beq_iff_eq]
    by_cases hko : k = c.obj
    · exact Or.inl hko
    refine Or.inr ?_
    simp only [notInB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine Or.inr ?_
    rw [objAll_eq]
    refine not_mem_unionAll fun s hs => not_mem_of_pair (f := diag) hzb fun hm => ?_
    have := hpt.1 (k, s, boxMap s diag)
      ⟨List.mem_flatMap.2 ⟨k, hk, List.mem_map_of_mem hs⟩, by simp [hko, hm]⟩
    exact not_mem_of_notInD this
  · -- junk of earlier components
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hjd
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    by_cases hlt : c'.stage < c.stage
    · refine Or.inr (List.all_eq_true.2 fun d hd => ?_)
      simp only [notInB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      refine Or.inr fun hmem => ?_
      have hab : inBox (boxMap d.2.1 fun x => diag (d.1⁻¹.apply x)) (diag q) = true := by
        have := inBox_boxMap (f := fun x => diag (d.1⁻¹.apply x)) hmem
        simpa [Motion.apply_inv_left] using this
      have hm := boxesMeet_of hzb hab
      have := hpt.2 (entryOf c'.stage d)
        ⟨List.mem_flatMap.2 ⟨(c'.stage, routePast [] c'.Ps c'.h),
          List.mem_map_of_mem (f := fun c => (c.stage, routePast [] c.Ps c.h)) hc',
          List.mem_map_of_mem hd⟩, by simp [entryOf, hlt, hm]⟩
      exact not_mem_of_notInD this hmem
    · exact Or.inl (not_lt.1 hlt)

/-- **If the piece-pair check passes, so does the catalogue check.** -/
theorem catalogueCheck_of_P (p : Program) (h : p.catalogueCheckP = true) :
    p.catalogueCheck = true := by
  simp only [catalogueCheckP, catalogueCheck, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun c hc => compOK_of_P p c (h.2 c hc)⟩

end Program

end Ant
