import Lpl.EdgeNodeSep

/-!
# Node parts keep clear of everything else

A node part is node `i` of level `l` entered on merge road `k` and reading bit `b`: the pieces
`nodeRoute k (mergeTime k) b` from the head `frame l i * mergeEntry k`. It is the node part at
frame `1`, moved (`nodePart_zone`, `nodePart_junk`), so it visits cells and leaves junk in the
node's box (`nodePart_coords`).

**`nodePart_ok_model`**: its own route check, with the node's cells as foreign cells (computed
facts, one per road and bit, in the node's frame). Its separations from everything else are in
`Lpl/NodePartApart.lean`.
-/

set_option linter.style.native false

-- the node's trail is a computed set: elaborating proofs about it must not unfold it (it would run
-- the ant for 6000 steps)
attribute [local irreducible] Ant.trail

namespace Ant

/-- The node's cells a node part must avoid, in the node's frame. -/
def nodeForeign (k : ℕ) (b : Bool) : Finset Pos :=
  (nodeCells 1 ∪ (if b then {nodeSwitch 1} else ∅)) \
    routeCells (nodeRoute k (Program.mergeTime k) b) (mergeEntry k)

/-- **A node part passes its own route check** (computed). -/
theorem nodePart_ok_model : ∀ k ∈ entryRoads, ∀ b : Bool,
    routeOK [] (nodeForeign k b) (nodeRoute k (Program.mergeTime k) b) (mergeEntry k) = true := by
  native_decide

theorem behind_iff (t q : Pos) :
    Behind ⟨3, t⟩ q ↔ dv q ≤ dv t - 1 ∧ du t - 3 ≤ du q ∧ du q ≤ du t + 7 := by
  have h3 : (-3 : Heading) = 1 := by decide
  simp only [Behind, Motion.apply, inv_def, h3, rotate_one, du, dv, Prod.fst_add, Prod.snd_add,
    Prod.fst_neg, Prod.snd_neg]
  omega

theorem behind_mul (g e : Motion) (c : Pos) : Behind (g * e) (g.apply c) ↔ Behind e c := by
  simp only [Behind, mul_inv_rev, Motion.apply_mul, Motion.apply_inv_left]

namespace Program

/-! ## A node part, placed -/

theorem nodePart_zone (p : Program) (l i k : ℕ) (b : Bool) :
    zoneList (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k) =
      (nodeZone k b).map (p.frame l i).apply :=
  zoneList_move _ _ _

theorem nodePart_junk (p : Program) (l i k : ℕ) (b : Bool) :
    routePast [] (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k) =
      shiftPast (p.frame l i) (nodeJunk k b) :=
  routePast_move (p.frame l i) _ [] _

/-- A cell of the node's box, placed at node `i` of level `l`, in lane and along. -/
theorem nodeBox_coords (p : Program) (l i : ℕ) {c : Pos} (hc : nodeBox.mem c) :
    2 * (l : ℤ) + 500 * i - 253 ≤ du ((p.frame l i).apply c) ∧
      du ((p.frame l i).apply c) ≤ 2 * l + 500 * i + 213 ∧
      p.along l - 172 ≤ dv ((p.frame l i).apply c) ∧
      dv ((p.frame l i).apply c) ≤ p.along l + 120 := by
  have hl := p.laneOf_frame l i
  have ha := p.alongOf_frame l i
  have := mem_translate hc (p.frame l i).trans
  rw [show p.frame l i = ⟨0, (p.frame l i).trans⟩ from rfl]
  simp only [laneOf, alongOf] at hl ha
  simp only [DBox.mem, nodeBox, du, dv] at this ⊢
  omega

/-- **Where a node part runs**: its visited cells and its junk lie in its node's box. -/
theorem nodePart_coords (p : Program) (l i : ℕ) {k : ℕ} (hk : k ∈ entryRoads) (b : Bool) :
    (∀ q ∈ zoneList (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k),
      ∃ c ∈ nodeZone k b, q = (p.frame l i).apply c ∧
        2 * (l : ℤ) + 500 * i - 253 ≤ du q ∧ du q ≤ 2 * l + 500 * i + 213 ∧
        p.along l - 172 ≤ dv q ∧ dv q ≤ p.along l + 120) ∧
    ∀ e ∈ routePast [] (nodeRoute k (mergeTime k) b) (p.frame l i * mergeEntry k), ∀ z ∈ e.2.1,
      2 * (l : ℤ) + 500 * i - 253 ≤ du (e.1⁻¹.apply z) ∧
        du (e.1⁻¹.apply z) ≤ 2 * l + 500 * i + 213 ∧
        p.along l - 172 ≤ dv (e.1⁻¹.apply z) ∧ dv (e.1⁻¹.apply z) ≤ p.along l + 120 := by
  obtain ⟨hz, hj, -⟩ := node_boxes k hk b
  refine ⟨fun q hq => ?_, fun e he z hz' => ?_⟩
  · rw [nodePart_zone, List.mem_map] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    exact ⟨c, hc, rfl, p.nodeBox_coords l i (hz c hc)⟩
  · rw [nodePart_junk] at he
    simp only [shiftPast, List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    have := p.nodeBox_coords l i (hj d hd z hz')
    simpa only [mul_inv_rev, inv_inv, Motion.apply_mul] using this

end Program

end Ant
