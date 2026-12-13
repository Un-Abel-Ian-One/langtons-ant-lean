import Lpl.ProofTypeCount
import Lpl.ParitySubgroup

/-!
# The G′ tag of a proof

The correctness proof follows the ant to a final head, at the motion
`finalHead ds = head (stairEnd true 0 ds)` given by the route's distances `ds`
(`pathElt_stair`). Its image in G′ is the proof's **G′ tag** (`tag`, `proofTag`).

* **Straight stretches vanish in G′.** A stretch of `d` periods moves by `d • (-2, -2)`, which
  lies in `N`. Only the turns leave a trace.
* **`tag_of_length`**: for **every** compiled layout, the tag depends only on the number of
  turns. **`tag_mod_four`**: and only on that number mod 4. The four values are listed in
  `tag_values`.
* **`verdict_of_tag`**: the tag determines the verdict (an odd number of turns turns the
  highway south-east, and the tag's rotation records that).

So the proof's classifications form a chain, from finest to coarsest:

> identity → route (78 types) → number of turns → G′ tag → verdict.

For the resolution checker (`resolution_tags`): the 78 proof types have 7 different numbers of
turns and only 3 different tags. The 4 accepted types share one tag, and the 74 rejected types
split between the other two, by the number of turns mod 4.

The full group G is exactly as fine as the route: for the resolution checker, the final head
motion in G separates all 78 proof types (`proofHead_eq_iff`, `card_proofHeads`). Passing to G′
collapses them to 3.

Standard axioms only.
-/

namespace Ant

/-! ## The tag -/

/-- The motion of the head the ant ends in, for route distances `ds`. -/
def finalHead (ds : List ℕ) : Motion := head (stairEnd true 0 ds).1 (stairEnd true 0 ds).2

/-- The G′ tag of a route. -/
def tag (ds : List ℕ) : G' := π (finalHead ds)

/-- The G′ tag of a 21-bit resolution proof. -/
def proofTag (bits : Fin 21 → Bool) : G' := tag (proofType bits).1

/-- Positions modulo `N`: `a (mod 2)` and `a + b (mod 4)`. -/
def pkey (p : Pos) : ZMod 2 × ZMod 4 := ((p.1 : ZMod 2), ((p.1 + p.2 : ℤ) : ZMod 4))

theorem two_zmod2 : (2 : ZMod 2) = 0 := by decide
theorem four_zmod4 : (4 : ZMod 4) = 0 := by decide

/-- A left turn (from south-west) adds `(1, 1)` to the key, whatever the distance. -/
theorem pkey_left (p : Pos) (d : ℕ) :
    pkey (p + d • seedShift + gL.trans) = pkey p + (1, 1) := by
  simp only [pkey, seedShift, gL, Prod.fst_add, Prod.snd_add, Prod.smul_mk, nsmul_eq_mul,
    Prod.mk_add_mk, Prod.mk.injEq]
  push_cast
  constructor
  · linear_combination (-(d : ZMod 2) - 18) * two_zmod2
  · linear_combination (-(d : ZMod 4) - 21) * four_zmod4

/-- A right turn (from south-east) adds `(0, 3)` to the key, whatever the distance. -/
theorem pkey_right (p : Pos) (d : ℕ) :
    pkey (p + rotate 3 (d • seedShift) + rotate 3 gR.trans) = pkey p + (0, 3) := by
  simp only [pkey, seedShift, gR, rotate, Prod.fst_add, Prod.snd_add, Prod.smul_mk,
    nsmul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq,
    show cs 3 = 0 by decide, show sn 3 = -1 by decide]
  push_cast
  constructor
  · linear_combination ((d : ZMod 2) + 11) * two_zmod2
  · linear_combination (-5 : ZMod 4) * four_zmod4

/-- The total key change of `n` turns starting in direction `sw`. -/
def turnKey : Bool → ℕ → ZMod 2 × ZMod 4
  | _, 0 => 0
  | true, n + 1 => (1, 1) + turnKey false n
  | false, n + 1 => (0, 3) + turnKey true n

/-- **Only the number of turns matters**: the end direction and the key of the end position
depend on the route only through its length. -/
theorem stairEnd_key : ∀ (ds : List ℕ) (sw : Bool) (p : Pos),
    (stairEnd sw p ds).1 = (if ds.length % 2 = 0 then sw else !sw) ∧
      pkey (stairEnd sw p ds).2 = pkey p + turnKey sw ds.length
  | [], sw, p => by simp [stairEnd, turnKey]
  | d :: ds, true, p => by
    obtain ⟨h1, h2⟩ := stairEnd_key ds false (p + d • seedShift + gL.trans)
    refine ⟨?_, ?_⟩
    · rw [stairEnd, h1]; simp only [List.length_cons]
      by_cases h : ds.length % 2 = 0
      · simp [h, show (ds.length + 1) % 2 ≠ 0 by omega]
      · simp [h, show (ds.length + 1) % 2 = 0 by omega]
    · rw [stairEnd, h2, pkey_left, List.length_cons, turnKey, add_assoc]
  | d :: ds, false, p => by
    obtain ⟨h1, h2⟩ := stairEnd_key ds true (p + rotate 3 (d • seedShift) + rotate 3 gR.trans)
    refine ⟨?_, ?_⟩
    · rw [stairEnd, h1]; simp only [List.length_cons]
      by_cases h : ds.length % 2 = 0
      · simp [h, show (ds.length + 1) % 2 ≠ 0 by omega]
      · simp [h, show (ds.length + 1) % 2 = 0 by omega]
    · rw [stairEnd, h2, pkey_right, List.length_cons, turnKey, add_assoc]

theorem kappa_head (sw : Bool) (p : Pos) :
    κ (head sw p) = (if sw then 0 else 3, (pkey p).1, (pkey p).2) := by
  cases sw <;> rfl

/-- The key of the final head, from the number of turns alone. -/
def tagKey (n : ℕ) : ZMod 4 × ZMod 2 × ZMod 4 :=
  (if n % 2 = 0 then 0 else 3, (turnKey true n).1, (turnKey true n).2)

theorem kappa_finalHead (ds : List ℕ) : κ (finalHead ds) = tagKey ds.length := by
  obtain ⟨h1, h2⟩ := stairEnd_key ds true 0
  rw [finalHead, kappa_head, h1, h2]
  simp only [tagKey, pkey, Prod.fst_zero, Prod.snd_zero, add_zero, Int.cast_zero]
  by_cases h : ds.length % 2 = 0 <;> simp [h]

/-- **The tag depends only on the number of turns**, for every compiled layout. -/
theorem tag_of_length (ds ds' : List ℕ) (h : ds.length = ds'.length) : tag ds = tag ds' :=
  (pi_eq_iff_kappa _ _).2 (by rw [kappa_finalHead, kappa_finalHead, h])

theorem turnKey_four (n : ℕ) : turnKey true (n + 4) = turnKey true n := by
  simp only [turnKey]
  rw [← add_assoc, ← add_assoc, ← add_assoc]
  rw [show ((1, 1) + (0, 3) + (1, 1) + (0, 3) : ZMod 2 × ZMod 4) = 0 by decide, zero_add]

theorem tagKey_mod (n : ℕ) : tagKey n = tagKey (n % 4) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · rw [Nat.mod_eq_of_lt hn]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
      rw [show 4 + m = m + 4 by omega, Nat.add_mod_right, ← ih m (by omega)]
      simp only [tagKey, turnKey_four, show (m + 4) % 2 = m % 2 by omega]

/-- **And only on the number of turns mod 4.** -/
theorem tag_mod_four (ds ds' : List ℕ) (h : ds.length % 4 = ds'.length % 4) : tag ds = tag ds' :=
  (pi_eq_iff_kappa _ _).2 (by rw [kappa_finalHead, kappa_finalHead, tagKey_mod, h, ← tagKey_mod])

/-- The four tags, as keys: 0 turns (mod 4) gives the identity. -/
theorem tag_values : tagKey 0 = (0, 0, 0) ∧ tagKey 1 = (3, 1, 1) ∧ tagKey 2 = (0, 1, 0) ∧
    tagKey 3 = (3, 0, 1) := by decide

/-- 0 turns (mod 4): the tag is the identity of G′. -/
theorem tag_zero (ds : List ℕ) (h : ds.length % 4 = 0) : tag ds = 1 := by
  have e : tag ds = tag [] := tag_mod_four _ _ (by simpa using h)
  rw [e]; rfl

/-- **The tag determines the verdict**, for every compiled layout: the verdict is whether the
tag's rotation is a quarter-turn (`3`). -/
theorem verdict_of_tag (t : BTree) (c : ℕ) (x : ℕ → Bool) (hc : x c = true) :
    t.eval x = decide ((κ' (tag (route t c x).1)).1 = 3) := by
  rw [eval_eq_route t c x hc, tag, kappa'_pi, kappa_finalHead]
  simp only [tagKey]
  by_cases h : (route t c x).1.length % 2 = 0
  · simp only [h, ite_true]
    decide
  · have h1 : (route t c x).1.length % 2 = 1 := by omega
    simp [h1]

/-! ## The resolution checker -/

/-- **The resolution checker's tags.** Its 78 proof types use 7 different numbers of turns
(0, 2, 4, 6, 8, 10 for rejected proofs, 9 for accepted ones) and only 3 different tags. -/
theorem resolution_tags :
    (resLeaves.map fun l => (proofType (ofList l)).1.length).dedup.length = 7 ∧
      (resLeaves.map fun l => tagKey (proofType (ofList l)).1.length).dedup.length = 3 ∧
      ((resLeaves.filter fun l => Res.resTree.eval (encodeInput 21 (ofList l))).map
        fun l => tagKey (proofType (ofList l)).1.length).dedup = [(3, 1, 1)] := by
  decide +kernel

/-- **The 2²¹ resolution proofs have exactly 3 different G′ tags.** -/
theorem card_proofTags : (Set.range proofTag).ncard = 3 := by
  have e : κ' '' Set.range proofTag =
      ↑(resLeaves.map fun l => tagKey (proofType (ofList l)).1.length).toFinset := by
    ext q
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨bits, rfl⟩, rfl⟩
      obtain ⟨l, hl, he⟩ := proofType_eq_rep bits
      refine ⟨l, hl, ?_⟩
      rw [proofTag, tag, kappa'_pi, kappa_finalHead, he]
    · rintro ⟨l, _, rfl⟩
      refine ⟨proofTag (ofList l), ⟨_, rfl⟩, ?_⟩
      rw [proofTag, tag, kappa'_pi, kappa_finalHead]
  rw [← Set.ncard_image_of_injective _ kappa'_injective, e, Set.ncard_coe_finset]
  decide +kernel

/-! ## The final head in G separates all 78 proof types -/

/-- The final head motion (in G) of a 21-bit resolution proof. -/
def proofHead (bits : Fin 21 → Bool) : Motion := finalHead (proofType bits).1

/-- The 78 representatives end at 78 different heads in G. -/
theorem rep_heads_nodup : (resLeaves.map fun l => finalHead (proofType (ofList l)).1).Nodup := by
  decide +kernel

/-- **The final head in G determines the proof type**: two resolution proofs end at the same
head exactly when they have the same route. -/
theorem proofHead_eq_iff (b b' : Fin 21 → Bool) :
    proofHead b = proofHead b' ↔ proofType b = proofType b' := by
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := proofType_eq_rep b
    obtain ⟨l', hl', he'⟩ := proofType_eq_rep b'
    rw [proofHead, proofHead, he, he'] at h
    rw [he, he', List.inj_on_of_nodup_map rep_heads_nodup hl hl' h]
  · intro h; rw [proofHead, proofHead, h]

/-- **The 2²¹ resolution proofs end at exactly 78 different heads in G**, one per proof type,
while G′ sees only 3 of them (`card_proofTags`). -/
theorem card_proofHeads : (Set.range proofHead).ncard = 78 := by
  have e : Set.range proofHead =
      ↑(resLeaves.map fun l => finalHead (proofType (ofList l)).1).toFinset := by
    ext m
    rw [Set.mem_range, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨bits, rfl⟩
      obtain ⟨l, hl, he⟩ := proofType_eq_rep bits
      exact ⟨l, hl, by rw [proofHead, he]⟩
    · rintro ⟨l, _, rfl⟩
      exact ⟨ofList l, rfl⟩
  rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup rep_heads_nodup, List.length_map,
    resLeaves_length]

end Ant
