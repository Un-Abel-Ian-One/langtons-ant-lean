import Lpl.LaneChain
import Lpl.Compose

/-!
# Layered branching programs, compiled to ant layouts

A **program** has levels of nodes; node `i` of level `l` reads a bit of the input (its variable,
`vars[l][i]`, by default bit `l`; a variable may be read again and again) and goes to node
`succ.1` (bit 0) or `succ.2` (bit 1) of the next level; the last level goes to **sinks**.
`Program.eval` runs it.

The compiler (`tools/bp_layout.py` is its Python twin) places node `i` of level `l` at lane
`2l + 500 i` and at the level's place along (`Program.along`), and routes each channel between
two levels: edge `j` gets its own up column (first road `30 j` periods), its own down column
(the same middle road for all, so that all down columns come after all up columns) and its own
track lane (64 apart, all 120 above the channel's sources and targets). A node's incoming edges
use merge roads 0, 16, 32, 52. A sink is a trail and two right turns, after which the ant runs
away south-east on the sink's own lane.

**`Program.reads`**: if the computed check `Program.check p xs` passes for an input `xs`, the ant
started on the first node's road 0 ends as the head of the sink `p.eval xs` on its whole road.
The check is a route check (`routeOKc`), with the layout's other cells in chunks (one per gadget
or edge), each with its own bounding box, so that a visited cell is looked up only in the few
chunks near it.
-/

namespace Ant

/-! ## Chunked route checks -/

/-- Each piece's own layout cells, in its frame along the route. -/
def cellChunks : List Piece → Motion → List (Finset Pos)
  | [], _ => []
  | G :: Gs, h => G.cells.image (h * G.start⁻¹).apply :: cellChunks Gs (h * G.start⁻¹ * G.out)

/-- The union of a list of sets. -/
def unionAll : List (Finset Pos) → Finset Pos
  | [] => ∅
  | c :: cs => c ∪ unionAll cs

theorem routeCells_eq (Gs : List Piece) (h : Motion) :
    routeCells Gs h = unionAll (cellChunks Gs h) := by
  induction Gs generalizing h with
  | nil => rfl
  | cons G Gs ih => simp only [routeCells, cellChunks, unionAll, ih]

theorem not_mem_unionAll {cs : List (Finset Pos)} {p : Pos} (h : ∀ c ∈ cs, p ∉ c) :
    p ∉ unionAll cs := by
  induction cs with
  | nil => simp [unionAll]
  | cons c cs ih =>
    simp only [unionAll, Finset.mem_union, not_or]
    exact ⟨h c List.mem_cons_self, ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')⟩

theorem unionAll_sdiff (cs : List (Finset Pos)) (R : Finset Pos) :
    unionAll (cs.map (· \ R)) = unionAll cs \ R := by
  induction cs with
  | nil => simp [unionAll]
  | cons c cs ih => simp only [List.map_cons, unionAll, ih, Finset.union_sdiff_distrib]

/-- Sets with their boxes. -/
def boxed (cs : List (Finset Pos)) : List (Finset Pos × Box) := cs.map fun c => (c, boxOf c)

/-- **The chunked route check**: as `routeOK`, with the cells still to come and the foreign cells
given as chunks with boxes. -/
def routeOKc (P : Past) (Fb : List (Finset Pos × Box)) : List Piece → Motion → Bool
  | [], _ => true
  | G :: Gs, h =>
    let g := h * G.start⁻¹
    let Eb := boxed (cellChunks Gs (g * G.out)) ++ Fb
    let J := G.junk
    G.valid &&
      (traj G.model G.time).all (fun q =>
        let p := g.apply q
        P.all (fun d => notInB d.2.1 d.2.2 (d.1.apply p)) &&
          Eb.all (fun c => notInB c.1 c.2 p)) &&
      routeOKc ((g⁻¹, J, boxOf J) :: P) Fb Gs (g * G.out)

/-- **Routes are correct when the chunked check passes.** -/
theorem route_known_c (Gs : List Piece) {P : Past} (hP : Boxed P) {Fc : List (Finset Pos)}
    {h : Motion} {s : State} (hok : routeOKc P (boxed Fc) Gs h = true)
    (hs : Known (clear P) ((seed.move h).addBlack (routeCells Gs h ∪ unionAll Fc)) s) :
    Known (clear (routePast P Gs h)) ((seed.move (routeEnd Gs h)).addBlack (unionAll Fc))
      (run (routeTime Gs) s) := by
  induction Gs generalizing P h s with
  | nil =>
    simpa [routeCells, routeEnd, routeTime, routePast, run] using hs
  | cons G Gs ih =>
    simp only [routeOKc, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨⟨hv, hz⟩, hrest⟩ := hok
    rw [routeCells, Finset.union_assoc] at hs
    have h1 := Piece.step G hv h hs fun q hq => by
      have hq' := hz q hq
      refine ⟨fun d hd => ?_, ?_⟩
      · have := hq'.1 d hd
        rw [hP d hd] at this
        exact not_mem_of_notInB this
      · rw [Finset.mem_union, not_or, routeCells_eq]
        have hE : ∀ c ∈ boxed (cellChunks Gs (h * G.start⁻¹ * G.out)) ++ boxed Fc,
            (h * G.start⁻¹).apply q ∉ c.1 := by
          intro c hc
          have := hq'.2 c hc
          have hb : c.2 = boxOf c.1 := by
            rcases List.mem_append.1 hc with hc | hc <;>
            · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc; rfl
          rw [hb] at this
          exact not_mem_of_notInB this
        refine ⟨not_mem_unionAll fun c hc => ?_, not_mem_unionAll fun c hc => ?_⟩
        · exact hE (c, boxOf c) (List.mem_append_left _ (List.mem_map_of_mem hc))
        · exact hE (c, boxOf c) (List.mem_append_right _ (List.mem_map_of_mem hc))
    have hP' : Boxed (((h * G.start⁻¹)⁻¹, G.junk, boxOf G.junk) :: P) := by
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · rfl
      · exact hP d hd
    have h2 := ih hP' hrest (h1.mono fun q hq =>
      ⟨(List.forall_mem_cons.1 hq).2, (List.forall_mem_cons.1 hq).1⟩)
    rw [routeTime, run_add]
    exact h2

/-! ## Programs -/

/-- A layered branching program: node `i` of level `l` reads a bit (its variable), and goes to
node `succ.1` of the next level on bit 0 and `succ.2` on bit 1; the last level goes to sinks. -/
structure Program where
  levels : List (List (ℕ × ℕ))
  sinks : ℕ
  /-- The variable each node reads: node `i` of level `l` reads `vars[l][i]`; a node not listed
  reads bit `l`. A variable may be read by many nodes, at any levels (read-many programs). -/
  vars : List (List ℕ) := []

namespace Program

/-- The variable node `i` of level `l` reads. -/
def varOf (p : Program) (l i : ℕ) : ℕ := (p.vars.getD l []).getD i l

/-- The bit node `i` of level `l` reads, for input `xs` (missing bits are 0). -/
def bitAt (p : Program) (xs : List Bool) (l i : ℕ) : Bool := xs.getD (p.varOf l i) false

/-- **What the program computes**: the sink an input reaches from node `i` of level `l`, with `m`
levels to go. -/
def evalFrom (p : Program) (xs : List Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, i => i
  | m + 1, l, i =>
    let succ := (p.levels.getD l []).getD i (0, 0)
    p.evalFrom xs m (l + 1) (if p.bitAt xs l i then succ.2 else succ.1)

def eval (p : Program) (xs : List Bool) : ℕ := p.evalFrom xs p.levels.length 0 0

/-- The number of nodes of level `l` (the sinks after the last level). -/
def width (p : Program) (l : ℕ) : ℕ :=
  if l < p.levels.length then (p.levels.getD l []).length else p.sinks

/-! ### Placement -/

/-- How long each merge road takes. -/
def mergeTime : ℕ → ℕ
  | 0 => 7096
  | 16 => 7128
  | 32 => 7160
  | 52 => 7860
  | _ => 0

/-- The translation to lane `ln`, along `al`. -/
def frameAt (ln al : ℤ) : Motion := ⟨0, ((ln + al) / 2, (ln - al) / 2)⟩

/-- The next level's place along, after a channel of `E` edges starting at `A₀`. -/
def nextAlong (A₀ : ℤ) (E : ℕ) : ℤ :=
  let need := 174 + 4 * (30 * ((E : ℤ) - 1) + (30 * ((E : ℤ) - 1) + 10) + 30) + (A₀ + 92) + 160
  need + (2 - (need - A₀)) % 4

/-- Each level's place along. -/
def along (p : Program) : ℕ → ℤ
  | 0 => 0
  | l + 1 => nextAlong (p.along l) (2 * p.width l)

/-- The frame of node `i` of level `l` (sink `i` for the level after the last). -/
def frame (p : Program) (l i : ℕ) : Motion := frameAt (2 * l + 500 * i) (p.along l)

/-! ### Channels -/

/-- The edges leaving level `l`, in order: for each node, bit 1 then bit 0, with the target. -/
def srcs (p : Program) (l : ℕ) : List (ℕ × Bool × ℕ) :=
  ((p.levels.getD l []).zipIdx).flatMap fun ⟨succ, i⟩ => [(i, true, succ.2), (i, false, succ.1)]

/-- Edge `j`'s merge road: 0, 16, 32, 52 for a node's first, second, … incoming edge. -/
def roadOf (p : Program) (l j : ℕ) : ℕ :=
  let t := ((p.srcs l).getD j (0, true, 0)).2.2
  [0, 16, 32, 52].getD (((p.srcs l).take j).countP fun e => e.2.2 == t) 0

def srcHead (p : Program) (l j : ℕ) : Motion :=
  let e := (p.srcs l).getD j (0, true, 0)
  nodeOut (p.frame l e.1) e.2.1

def tgtHead (p : Program) (l j : ℕ) : Motion :=
  p.frame (l + 1) ((p.srcs l).getD j (0, true, 0)).2.2 * mergeEntry (p.roadOf l j)

/-- The lowest track: 120 above every source and target of the channel. -/
def top (p : Program) (l : ℕ) : ℤ :=
  let f := fun j => max (laneOf (p.srcHead l j)) (laneOf (p.tgtHead l j))
  ((List.range (p.srcs l).length).map f).foldl max (f 0) + 120

/-- **Edge `j` of channel `l`**: first road `30 j`, up to its track, the common middle road, down
to its target's lane, and on to the target. -/
def edge (p : Program) (l j : ℕ) : List Piece :=
  let src := p.srcHead l j
  let tgt := p.tgtHead l j
  let S : ℕ := 30 * ((p.srcs l).length - 1) + 10
  let T₀ := p.top l + 64 * j
  let T := T₀ + (laneOf src + 74 - T₀) % 4
  let u := (T - laneOf src - 74) / 4
  let e := (laneOf tgt - laneOf src + 26) / 4
  let n := (alongOf tgt - alongOf src - 174) / 4 - 30 * (j : ℤ) - S
  edgePieces (30 * j) u.toNat S (u - e).toNat n.toNat

/-! ### Sinks, routes and the layout -/

def sinkCells (g : Motion) : Finset Pos :=
  trail.image g.apply ∪ {(g * mergeExit).apply cellR, (g * mergeExit * gR * fwd 20).apply cellR}

/-- The head a sink sends the ant away as. -/
def sinkHead (g : Motion) : Motion := g * mergeExit * gR * fwd 20 * gR

def sinkRoute (k : ℕ) : List Piece := [.merge k (mergeTime k), .turnR, .road 20, .turnR]

/-- The route from node `i` of level `l`, entered on road `k`, with `m` levels to go. -/
def routeFrom (p : Program) (xs : List Bool) : ℕ → ℕ → ℕ → ℕ → List Piece
  | 0, _, _, k => sinkRoute k
  | m + 1, l, i, k =>
    let b := p.bitAt xs l i
    let j := 2 * i + if b then 0 else 1
    nodeRoute k (mergeTime k) b ++ p.edge l j ++
      p.routeFrom xs m (l + 1) ((p.srcs l).getD j (0, true, 0)).2.2 (p.roadOf l j)

def route (p : Program) (xs : List Bool) : List Piece := p.routeFrom xs p.levels.length 0 0 0

/-- Where the ant starts: on road 0 of the first node. -/
def startHead (p : Program) : Motion := p.frame 0 0 * mergeEntry 0

/-- The cells of node `i` of level `l`, with its switch cell black iff `sw`: the node and the turn
cells of its two edges. -/
def nodeObj (p : Program) (l i : ℕ) (sw : Bool) : Finset Pos :=
  nodeCells (p.frame l i) ∪ (if sw then {nodeSwitch (p.frame l i)} else ∅) ∪
    routeCells (p.edge l (2 * i)) (p.srcHead l (2 * i)) ∪
    routeCells (p.edge l (2 * i + 1)) (p.srcHead l (2 * i + 1))

/-- The layout's objects: `(l, i)` is node `i` of level `l`, and `(L, i)` sink `i`, where `L` is the
number of levels. -/
def objKeys (p : Program) : List (ℕ × ℕ) :=
  ((List.range p.levels.length).flatMap fun l => (List.range (p.width l)).map fun i => (l, i)) ++
    (List.range p.sinks).map fun i => (p.levels.length, i)

/-- An object's cells for input `xs` (a node's switch cell black iff the bit it reads is 1). -/
def objX (p : Program) (xs : List Bool) (o : ℕ × ℕ) : Finset Pos :=
  if o.1 < p.levels.length then p.nodeObj o.1 o.2 (p.bitAt xs o.1 o.2)
  else sinkCells (p.frame p.levels.length o.2)

/-- The layout, in chunks: one per object. -/
def chunks (p : Program) (xs : List Bool) : List (Finset Pos) := p.objKeys.map (p.objX xs)

/-- The start state for input `xs`. -/
def start (p : Program) (xs : List Bool) : State :=
  (seed.move p.startHead).addBlack (unionAll (p.chunks xs))

/-- The output head for input `xs`. -/
def outHead (p : Program) (xs : List Bool) : Motion :=
  sinkHead (p.frame p.levels.length (p.eval xs))

/-- **The check for one input**: the route lies in the layout, ends at the right sink's head,
passes the chunked route check, and leaves nothing on that head's road. -/
def check (p : Program) (xs : List Bool) : Bool :=
  let R := routeCells (p.route xs) p.startHead
  let Fc := (p.chunks xs).map (· \ R)
  decide (R ⊆ unionAll (p.chunks xs)) &&
    decide (routeEnd (p.route xs) p.startHead = p.outHead xs) &&
    routeOKc [] (boxed Fc) (p.route xs) p.startHead &&
    endOK (routePast [] (p.route xs) p.startHead) (unionAll Fc) (p.outHead xs)

/-- **The ant runs the program**: if the check passes for `xs`, the ant ends as the head of the
sink `p.eval xs`, on that head's whole road. -/
theorem reads (p : Program) (xs : List Bool) (hc : p.check xs = true) :
    Known (onRoad (p.outHead xs)) (seed.move (p.outHead xs))
      (run (routeTime (p.route xs)) (p.start xs)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hsub, hend⟩, hok⟩, hfin⟩ := hc
  set R := routeCells (p.route xs) p.startHead
  have hU : unionAll ((p.chunks xs).map (· \ R)) = unionAll (p.chunks xs) \ R := unionAll_sdiff _ _
  have hs : Known (clear []) ((seed.move p.startHead).addBlack
      (R ∪ unionAll ((p.chunks xs).map (· \ R)))) (p.start xs) := by
    rw [hU, Finset.union_sdiff_of_subset hsub]
    exact ShiftedCopy.refl _ _
  have h := route_known_c _ (fun d hd => by cases hd) hok hs
  rw [hend] at h
  exact route_strip h hfin

/-- **And it runs away on a highway.** -/
theorem highway (p : Program) (xs : List Bool) (hc : p.check xs = true) :
    IsHighway (run (routeTime (p.route xs)) (p.start xs)) 0 104 := by
  have hk := reads p xs hc
  have hk' : Known (onRoad (p.outHead xs)) ((seed.move (p.outHead xs)).addBlack ∅)
      (run (routeTime (p.route xs)) (p.start xs)) := by
    rw [State.addBlack_empty]; exact hk
  exact Known.highway hk' (fun _ => Finset.notMem_empty _) (onRoad_road _)

end Program

end Ant
