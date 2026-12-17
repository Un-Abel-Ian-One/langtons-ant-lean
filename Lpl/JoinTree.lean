import Lpl.Assembly

/-!
# Join trees: any in-degree, provably

A node's conveyor takes at most four incoming edges. **`joinTree`** makes any program well formed
by inserting **join levels** after each level whose next level has a node with more: a join is a
node whose two edges go to the same node, so its bit does not matter.

**`split`**: number the edges into each target `t` of the next level by their **rank** (how many
edges before them go to `t`); with `d` edges into `t`, the join level has `⌈d / 4⌉` joins for `t`,
and the edge of rank `r` goes to join `r / 4`: at most four edges each. The joins send both bits to
`t`, so `t` now has `2 ⌈d / 4⌉` incoming edges: fewer than `d` when `d > 4`. **`joinParts`** splits
again until no node has more than four.
-/

namespace Ant

namespace Program

/-- The targets of a level's edges, in edge order (node by node, bit 1 then bit 0). -/
def tgts (cur : List (ℕ × ℕ)) : List ℕ := cur.flatMap fun s => [s.2, s.1]

/-- How many of a level's edges go to `t`. -/
def deg (cur : List (ℕ × ℕ)) (t : ℕ) : ℕ := (tgts cur).count t

/-- The largest in-degree of the next level (of width `w`). -/
def maxDeg (cur : List (ℕ × ℕ)) (w : ℕ) : ℕ := ((List.range w).map (deg cur)).foldl max 0

/-- The rank of edge `j` among the edges into its target. -/
def rank (cur : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  ((tgts cur).take j).count ((tgts cur).getD j 0)

/-- The joins of target `t`. -/
def nJoins (cur : List (ℕ × ℕ)) (t : ℕ) : ℕ := (deg cur t + 3) / 4

/-- Where the joins of target `t` begin: after those of the targets before it. -/
def off (cur : List (ℕ × ℕ)) (t : ℕ) : ℕ := ((List.range t).map (nJoins cur)).sum

/-- The join edge `j` goes to. -/
def joinOf (cur : List (ℕ × ℕ)) (j : ℕ) : ℕ := off cur ((tgts cur).getD j 0) + rank cur j / 4

/-- **One split**: the level sent to the joins, and the joins (each sending both bits to its
target). -/
def split (cur : List (ℕ × ℕ)) (w : ℕ) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  ((List.range cur.length).map fun i => (joinOf cur (2 * i + 1), joinOf cur (2 * i)),
    (List.range w).flatMap fun t => List.replicate (nJoins cur t) (t, t))

/-- A level and the join levels after it, splitting while a node of the next level (width `w`)
has more than four incoming edges (`fuel` bounds the splits). -/
def joinParts (w : ℕ) : ℕ → List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | 0, cur => [cur]
  | f + 1, cur =>
    if maxDeg cur w ≤ 4 then [cur] else (split cur w).1 :: joinParts w f (split cur w).2

/-- The parts for level `l` of `p`. -/
def partsOf (p : Program) (l : ℕ) : List (List (ℕ × ℕ)) :=
  joinParts (p.width (l + 1)) (maxDeg (p.levels.getD l []) (p.width (l + 1))) (p.levels.getD l [])

/-- **Insert join trees** wherever a node has more than four incoming edges. Every original node
keeps its variable; joins read variable 0 (their bit does not matter). -/
def joinTree (p : Program) : Program :=
  { levels := ((List.range p.levels.length).map p.partsOf).flatMap id, sinks := p.sinks,
    vars := ((List.range p.levels.length).map fun l =>
      ((List.range (p.width l)).map (p.varOf l)) ::
        ((p.partsOf l).drop 1).map fun lv => lv.map fun _ => 0).flatMap id }

end Program

end Ant
