import Lpl.Hilbert
import Lpl.Collapse
import Lpl.CompactChecker

/-!
# A derivation checker for the ant: the proof of `A → A` gets a route

Derivations of any size are not a fixed-size Boolean function, so this checker fixes the
**shape** of the classic derivation of `A → A` and encodes the choices within it:

* lines 1, 2 and 4 are axiom instances; line 3 is modus ponens from lines 2 and 1; line 5 is
  modus ponens from lines 4 and 3;
* each axiom line is 5 bits: the schema (2 bits: K, S, CP, or an invalid code) and what is
  substituted for `A`, `B`, `C` (1 bit each: `A` or `A → A`).

15 bits, 32 768 candidate derivations. `skelChecker` accepts exactly those that the derivation
checker `checkDeriv` accepts and that end in `A → A`.

* `skelChecker_sound`: an accepted candidate really is a derivation, so `A → A` is provable.
* `skelTree_correct`: the pruned decision tree computes the checker, on all 32 768 inputs
  (`skelTree_check`, by `native_decide`), so the ant runs it (`ant_checks_derivations`).
* **`skel_types`**: exactly 4 candidates are accepted (the classic derivation; they differ only in
  what is substituted for `C` in the two K lines, which K never uses), and the 32 768 candidates
  have exactly 21 proof types.
* **`skel_collapse`**: collapsing the checker removes the tests that cannot matter: 14 proof
  types remain, and the 4 accepted candidates become **one**. Up to irrelevant choices, this
  skeleton has a unique proof of `A → A`.
* `id_route`: the proof's route has 3 turns (it consults 3 true facts), while the statement
  `A → A` has the fingerprint `[1, 3]` (`id_fingerprint`). Proof and statement are different
  objects to the ant.

Standard axioms only, except `skelTree_check` (`native_decide`) and the gadget facts behind
`ant_checks_derivations`.
-/

set_option linter.style.native false

namespace Ant

/-- The substitution menu: bit `0` is `A`, bit `1` is `A → A`. -/
def menu (b : Bool) : Form := if b then .imp fA fA else fA

/-- The schema code: `00` K, `01` S, `10` CP, `11` invalid. -/
def schemaCode (hi lo : Bool) : Option (Fin 3) :=
  match hi, lo with
  | false, false => some 0
  | false, true => some 1
  | true, false => some 2
  | true, true => none

/-- An axiom line from 5 bits starting at `o`. An invalid schema code gives a line that the
checker rejects. -/
def axLine (x : ℕ → Bool) (o : ℕ) : Form × Just :=
  match schemaCode (x o) (x (o + 1)) with
  | some k =>
    ((schema k).subst (sub3 (menu (x (o + 2))) (menu (x (o + 3))) (menu (x (o + 4)))),
      .ax k (menu (x (o + 2))) (menu (x (o + 3))) (menu (x (o + 4))))
  | none => (fA, .ax 0 fA fA fA)

/-- The conclusion of an implication (a placeholder otherwise). -/
def concl : Form → Form
  | .imp _ q => q
  | _ => fA

/-- The candidate derivation encoded by `x`. -/
def skelDeriv (x : ℕ → Bool) : List (Form × Just) :=
  let l1 := axLine x 0
  let l2 := axLine x 5
  let l4 := axLine x 10
  let f3 := concl l1.1
  [l1, l2, (f3, .mp 1 0), l4, (concl f3, .mp 3 2)]

/-- **The checker**: the candidate is a derivation, and it ends in `A → A`. -/
def skelChecker (x : ℕ → Bool) : Bool :=
  checkDeriv [] (skelDeriv x) && decide (concl (concl (axLine x 0).1) = .imp fA fA)

/-- **An accepted candidate is a real derivation of `A → A`.** -/
theorem skelChecker_sound (x : ℕ → Bool) (h : skelChecker x = true) : Provable (.imp fA fA) := by
  simp only [skelChecker, Bool.and_eq_true, decide_eq_true_eq] at h
  have := checkDeriv_sound [] (skelDeriv x) (by simp) h.1 (concl (concl (axLine x 0).1))
    (by simp [skelDeriv])
  rwa [h.2] at this

/-! ## The ant runs it -/

/-- The 4 accepted candidates. -/
def skelValid : List (List Bool) :=
  ["010100001000000", "010100001000001", "010100001100000", "010100001100001"].map
    Res.ofString

/-- The pruned decision tree. -/
def skelTree : BTree := BTree.trie 0 15 skelValid

/-- **The tree computes the checker on all 32 768 inputs.** This finite check is evaluated by
`native_decide`: checking it in Lean's kernel exhausted the memory of the machine it was
developed on (see the trust section in the README). -/
theorem skelTree_check :
    Res.forallBits (fun x => skelTree.eval x == skelChecker x) 15 (fun _ => true) = true := by
  native_decide

theorem skelTree_correct (bits : Fin 15 → Bool) :
    skelTree.eval (encodeInput 15 bits) = skelChecker (encodeInput 15 bits) := by
  have h := Res.forallBits_spec _ 15 _ (encodeInput 15 bits) skelTree_check
    (fun i hi => by simp [encodeInput, show ¬ i < 15 by omega])
  simpa using h

/-- **The ant checks derivations**: on every 15-bit candidate, the ant ends on a highway heading
south-east exactly when the candidate is a derivation of `A → A`. -/
theorem ant_checks_derivations (bits : Fin 15 → Bool) :
    ∃ T, IsHighway (seed.addBlack ((compileL skelTree false 15 true 0 0 1 1).1.black
        (encodeInput 15 bits))) T 104 ∧
      ((run (T + 104) (seed.addBlack ((compileL skelTree false 15 true 0 0 1 1).1.black
          (encodeInput 15 bits)))).pos -
        (run T (seed.addBlack ((compileL skelTree false 15 true 0 0 1 1).1.black
          (encodeInput 15 bits)))).pos = shiftSE ↔
          skelChecker (encodeInput 15 bits) = true) := by
  have h := ant_computes skelTree 15 (encodeInput 15 bits) (by simp [encodeInput])
  rwa [skelTree_correct] at h

/-! ## Proof types, and collapse -/

/-- A 15-bit candidate from a list of bits. -/
def ofList15 (l : List Bool) : Fin 15 → Bool := fun i => l.getD i false

/-- The proof type (route) of a candidate. -/
def skelType (bits : Fin 15 → Bool) : List ℕ × List Pos := route skelTree 15 (encodeInput 15 bits)

theorem skel_rep_decisions : ∀ l ∈ skelTree.leafPaths,
    skelTree.decisions (encodeInput 15 (ofList15 l)) = l := by
  decide +kernel

theorem skel_rep_routes_nodup : (skelTree.leafPaths.map fun l => skelType (ofList15 l)).Nodup := by
  decide +kernel

/-- **4 accepted candidates, and 21 proof types.** -/
theorem skel_types :
    (skelTree.leafPaths.filter fun l => skelTree.eval (encodeInput 15 (ofList15 l))).length = 4 ∧
      (Set.range skelType).ncard = 21 := by
  refine ⟨by decide +kernel, ?_⟩
  have e : Set.range skelType =
      ↑(skelTree.leafPaths.map fun l => skelType (ofList15 l)).toFinset := by
    ext r
    rw [Set.mem_range, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨bits, rfl⟩
      have hm := decisions_mem_leafPaths (encodeInput 15 bits) skelTree
      exact ⟨_, hm, route_of_decisions _ _ _ _ (by simp [encodeInput]) (by simp [encodeInput])
        (skel_rep_decisions _ hm)⟩
    · rintro ⟨l, _, rfl⟩
      exact ⟨_, rfl⟩
  rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup skel_rep_routes_nodup, List.length_map]
  decide +kernel

/-- The number of leaves that accept. -/
def BTree.acceptLeaves : BTree → ℕ
  | .leaf b => if b then 1 else 0
  | .br _ lo hi => lo.acceptLeaves + hi.acceptLeaves

/-- **Collapse**: 14 proof types remain, and the 4 accepting leaves become one. -/
theorem skel_collapse :
    skelTree.acceptLeaves = 4 ∧ skelTree.collapse.leafPaths.length = 14 ∧
      skelTree.collapse.acceptLeaves = 1 := by
  decide +kernel

/-- **The proof's route**: the classic derivation consults 3 true facts and takes 3 turns. -/
theorem id_route :
    skelChecker (encodeInput 15 (ofList15 (Res.ofString "010100001000000"))) = true ∧
      skelTree.trueFacts (encodeInput 15 (ofList15 (Res.ofString "010100001000000"))) = 3 ∧
      (skelType (ofList15 (Res.ofString "010100001000000"))).1.length = 3 := by
  decide +kernel

end Ant
