import Lpl.HighwayCycle
import Lpl.Seed
import Lpl.Symmetry
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel

/-!
# The classic highway fills the even half of G′

* `χ : G → ℤ/2`, `χ(r, (a, b)) = r + a + b (mod 2)`, is a homomorphism. Every step of the ant
  turns by an odd amount and moves by a vector with odd coordinate sum, so every walk lies in
  its kernel `K`, the **even motions** (`walk_mem_K`).
* `N_eq_TL`: the normal closure `N = ⟨⟨g⟩⟩` of the classic cycle is exactly the group of
  translations by the lattice `{(a, b) | a even, a + b ≡ 0 (mod 4)}`. So `π m = π m'` can be
  decided from a key `κ m ∈ ℤ/4 × ℤ/2 × ℤ/4` (`pi_eq_iff_kappa`).
* `card_Gprime`: G′ has exactly 32 elements. `card_K'`: the image `K′ = π(K)` has exactly 16.
* `comap_K'`: the lift of `K′` back to G is exactly `K` (since `N ≤ K`).
* **`classic_visits`**: on the classic highway, the walk through one period visits **every**
  element of `K′` and nothing else. The subset of G′ that the highway traces out is a whole
  subgroup of index 2, and its lift to G is the subgroup of even motions.
* **The odd half** (`odd_half`, `card_odd_half`): the other 16 elements of G′ are exactly the
  images of the odd motions. It is a coset, not a subgroup (`one_not_odd`), and no walk ever
  reaches it (`quarter_turn_odd`, `unit_shift_odd` are examples).
* **Absolute frames** (`frame_half`): measured from the origin facing north, the ant's frame
  stays in the half it started in for ever; `χ` of the frame is the parity invariant `par`
  (`chiAdd_frame`). The seed starts facing west, an odd frame, so its ant lives in the odd half
  (`seed_frames_odd`).

Standard axioms only.
-/

namespace Ant

/-! ## The parity homomorphism -/

/-- `r + a + b (mod 2)`. -/
def chiAdd (m : Motion) : ZMod 2 := (m.rot.val : ZMod 2) + ((m.trans.1 + m.trans.2 : ℤ) : ZMod 2)

/-- **The parity homomorphism** `χ : G → ℤ/2` (written multiplicatively). -/
def χ : Motion →* Multiplicative (ZMod 2) where
  toFun m := Multiplicative.ofAdd (chiAdd m)
  map_one' := rfl
  map_mul' m n := by
    rw [← ofAdd_add]
    congr 1
    have h := rotate_sum_mod_two m.rot n.trans
    simp only [chiAdd, mul_def, val_add_mod_two, Prod.fst_add, Prod.snd_add]
    push_cast at h ⊢
    linear_combination h

/-- The even motions: the kernel of `χ`. -/
abbrev K : Subgroup Motion := χ.ker

theorem stepMotion_mem_K : ∀ c : Color, stepMotion c ∈ K := by
  intro c; rw [K, MonoidHom.mem_ker]; revert c; decide

theorem wordMotion_mem_K (w : List Color) : wordMotion w ∈ K := by
  unfold wordMotion
  apply list_prod_mem
  intro x hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
  exact stepMotion_mem_K c

/-- **Every walk is an even motion.** -/
theorem walk_mem_K (s : State) (n : ℕ) : walk s n ∈ K := wordMotion_mem_K _

/-! ## The normal closure of the classic cycle -/

/-- The lattice of `N`: `a` even and `a + b ≡ 0 (mod 4)` (so `b` is even too). -/
def lam (v : Pos) : Prop := 2 ∣ v.1 ∧ 4 ∣ v.1 + v.2

instance (v : Pos) : Decidable (lam v) := by unfold lam; infer_instance

theorem cs_sn_cases : ∀ r : Heading, (cs r = 1 ∧ sn r = 0) ∨ (cs r = 0 ∧ sn r = 1) ∨
    (cs r = -1 ∧ sn r = 0) ∨ (cs r = 0 ∧ sn r = -1) := by decide

theorem lam_rotate (r : Heading) (v : Pos) : lam (rotate r v) ↔ lam v := by
  obtain ⟨a, b⟩ := v
  rcases cs_sn_cases r with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [lam, rotate, h1, h2] <;> omega

/-- Translations by the lattice. -/
def TL : Subgroup Motion where
  carrier := {m | m.rot = 0 ∧ lam m.trans}
  one_mem' := ⟨rfl, by simp [lam, one_def]⟩
  mul_mem' := by
    rintro ⟨r, t⟩ ⟨r', t'⟩ ⟨hr, h1, h2⟩ ⟨hr', h3, h4⟩
    simp only at hr hr' h1 h2 h3 h4
    subst hr hr'
    refine ⟨by simp [mul_def], ?_, ?_⟩ <;> simp only [mul_def, rotate_zero, Prod.fst_add,
      Prod.snd_add] <;> omega
  inv_mem' := by
    rintro ⟨r, t⟩ ⟨hr, h1, h2⟩
    simp only at hr h1 h2
    subst hr
    refine ⟨by simp [inv_def], ?_, ?_⟩ <;> simp only [inv_def, neg_zero, rotate_zero,
      Prod.fst_neg, Prod.snd_neg] <;> omega

theorem rotate_cancel' (r : Heading) (q : Pos) : rotate r (rotate (-r) q) = q := by
  rw [← rotate_add, add_neg_cancel, rotate_zero]

theorem conj_trans (h : Motion) (t : Pos) : h * ⟨0, t⟩ * h⁻¹ = ⟨0, rotate h.rot t⟩ := by
  refine Motion.ext ?_ ?_
  · simp [mul_def, inv_def]
  · simp only [mul_def, inv_def, add_zero, rotate_cancel', rotate_neg_vec]
    abel

instance TL_normal : TL.Normal := ⟨fun n hn h => by
  obtain ⟨hr, hl⟩ := hn
  have e : n = ⟨0, n.trans⟩ := Motion.ext hr rfl
  rw [e, conj_trans]
  exact ⟨rfl, (lam_rotate _ _).2 hl⟩⟩

/-- **`N` is exactly the lattice translations.** -/
theorem N_eq_TL : N = TL := by
  apply le_antisymm
  · exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ⟨rfl, by decide⟩)
  · rintro ⟨r, t⟩ ⟨hr, ⟨k, hk⟩, ⟨q, hq⟩⟩
    simp only at hr hk hq
    subst hr
    have hg : g ∈ N := Subgroup.subset_normalClosure rfl
    have hg2 : (⟨0, (2, 2)⟩ : Motion) ∈ N := by
      have := (Subgroup.normalClosure_normal (s := ({g} : Set Motion))).conj_mem g hg ⟨1, 0⟩
      rwa [show (⟨1, 0⟩ : Motion) * g * (⟨1, 0⟩ : Motion)⁻¹ = ⟨0, (2, 2)⟩ by decide] at this
    have hdecomp : t = (q - k) • ((-2 : ℤ), (2 : ℤ)) + q • ((2 : ℤ), (2 : ℤ)) := by
      ext <;> simp <;> linarith
    have e : (⟨0, t⟩ : Motion) = transHom (Multiplicative.ofAdd t) := rfl
    rw [e, hdecomp, ofAdd_add, ofAdd_zsmul, ofAdd_zsmul, map_mul, map_zpow, map_zpow]
    exact mul_mem (zpow_mem hg _) (zpow_mem hg2 _)

/-! ## Deciding equality in G′ -/

/-- The key of a motion: rotation, `a (mod 2)` and `a + b (mod 4)`. -/
def κ (m : Motion) : ZMod 4 × ZMod 2 × ZMod 4 :=
  (m.rot, ((m.trans.1 : ℤ) : ZMod 2), ((m.trans.1 + m.trans.2 : ℤ) : ZMod 4))

theorem inv_mul_motion (m m' : Motion) :
    m⁻¹ * m' = ⟨-m.rot + m'.rot, rotate (-m.rot) (m'.trans - m.trans)⟩ := by
  refine Motion.ext rfl ?_
  simp only [mul_def, inv_def, rotate_neg_vec, rotate_sub]
  abel

theorem pi_eq_iff (m m' : Motion) : π m = π m' ↔ m.rot = m'.rot ∧ lam (m'.trans - m.trans) := by
  change (m : G') = m' ↔ _
  rw [QuotientGroup.eq, N_eq_TL, inv_mul_motion]
  change -m.rot + m'.rot = 0 ∧ lam (rotate (-m.rot) _) ↔ _
  rw [lam_rotate, neg_add_eq_zero]

/-- **Two motions have the same image in G′ exactly when their keys agree.** -/
theorem pi_eq_iff_kappa (m m' : Motion) : π m = π m' ↔ κ m = κ m' := by
  rw [pi_eq_iff]
  simp only [κ, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub, lam, Prod.fst_sub,
    Prod.snd_sub]
  push_cast
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, by omega⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, by omega⟩

/-! ## Counting -/

abbrev Q := ZMod 4 × ZMod 2 × ZMod 4

/-- The key's parity condition: `r + (a + b)` even. -/
def Pq (q : Q) : Prop := (q.1.val + q.2.2.val) % 2 = 0

instance : DecidablePred Pq := fun q => by unfold Pq; infer_instance

theorem mem_K_iff (m : Motion) : m ∈ K ↔ Pq (κ m) := by
  rw [K, MonoidHom.mem_ker]
  change Multiplicative.ofAdd (chiAdd m) = Multiplicative.ofAdd 0 ↔ _
  rw [Equiv.apply_eq_iff_eq]
  simp only [chiAdd, Pq, κ]
  have hv := ZMod.val_intCast (n := 4) (m.trans.1 + m.trans.2)
  have hr := m.rot.val_lt
  rw [show ((m.rot.val : ZMod 2) + ((m.trans.1 + m.trans.2 : ℤ) : ZMod 2)) =
      (((m.rot.val : ℤ) + (m.trans.1 + m.trans.2) : ℤ) : ZMod 2) by push_cast; ring,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  omega

/-- A motion with a given key. -/
def rep (q : Q) : Motion := ⟨q.1, ((q.2.1.val : ℤ), (q.2.2.val : ℤ) - q.2.1.val)⟩

theorem kappa_rep : ∀ q : Q, κ (rep q) = q := by decide

/-- The key of a point of G′, through any representative. -/
noncomputable def κ' (x : G') : Q := κ (Quotient.out x)

theorem pi_out (x : G') : π (Quotient.out x) = x := QuotientGroup.out_eq' x

theorem kappa'_pi (m : Motion) : κ' (π m) = κ m :=
  (pi_eq_iff_kappa _ _).1 (pi_out (π m))

theorem kappa'_injective : Function.Injective κ' := fun x y h => by
  rw [← pi_out x, ← pi_out y]; exact (pi_eq_iff_kappa _ _).2 h

theorem kappa'_surjective : Function.Surjective κ' := fun q => ⟨π (rep q), by
  rw [kappa'_pi, kappa_rep]⟩

/-- **G′ has exactly 32 elements.** -/
theorem card_Gprime : Nat.card G' = 32 := by
  rw [Nat.card_eq_of_bijective κ' ⟨kappa'_injective, kappa'_surjective⟩]
  simp

/-- The image of the even motions in G′. -/
def K' : Subgroup G' := K.map π

theorem kappa'_image_K' : κ' '' (K' : Set G') = {q | Pq q} := by
  ext q
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    rw [kappa'_pi]; exact (mem_K_iff m).1 hm
  · intro hq
    refine ⟨π (rep q), ⟨rep q, (mem_K_iff _).2 (by rw [kappa_rep]; exact hq), rfl⟩, ?_⟩
    rw [kappa'_pi, kappa_rep]

/-- **The even half of G′ has exactly 16 elements.** -/
theorem card_K' : (K' : Set G').ncard = 16 := by
  rw [← Set.ncard_image_of_injective _ kappa'_injective, kappa'_image_K']
  rw [show {q : Q | Pq q} = ↑(Finset.univ.filter Pq) by ext; simp]
  rw [Set.ncard_coe_finset]
  decide

/-- `N ≤ K`: the classic cycle is an even motion. -/
theorem N_le_K : N ≤ K :=
  Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ((mem_K_iff g).2 (by decide)))

/-- **The lift of `K′` back to G is exactly the even motions.** -/
theorem comap_K' : K'.comap π = K := by
  rw [K', Subgroup.comap_map_eq, π, QuotientGroup.ker_mk']
  exact sup_eq_left.2 N_le_K

/-! ## The classic highway visits all of `K′` -/

/-- The classic highway's word, read from the seed. -/
def classicWord : List Color :=
  [1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0,
    1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0,
    0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0]

theorem seed_word : bits seed 104 = classicWord := by decide +kernel

/-- The keys of the walk's first 104 prefixes are exactly the 16 even keys. -/
theorem classic_keys : ∀ q : Q,
    Pq q ↔ ∃ i ∈ List.range 104, κ (wordMotion (classicWord.take i)) = q := by
  decide +kernel

theorem bits_take (s : State) {i n : ℕ} (h : i ≤ n) : (bits s n).take i = bits s i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bits_add, List.take_left' (bits_length s i)]

/-- **The classic highway fills the even half of G′.** For any ant on the classic highway
(reading the seed's word from step `T`), the walk through one period, read in G′, visits
exactly the 16 elements of `K′`. -/
theorem classic_visits (s : State) (T : ℕ) (hw : bits (run T s) 104 = bits seed 104) :
    Set.range (fun i : Fin 104 => π (wordMotion (bits (run T s) i))) = (K' : Set G') := by
  have hpre : ∀ i : Fin 104, bits (run T s) i = classicWord.take i := by
    intro i
    rw [← bits_take (run T s) (Nat.le_of_lt i.2), hw, seed_word]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, wordMotion_mem_K _, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨i, hi, hk⟩ := (classic_keys (κ m)).1 ((mem_K_iff m).1 hm)
    refine ⟨⟨i, List.mem_range.1 hi⟩, ?_⟩
    change π (wordMotion (bits (run T s) i)) = π m
    rw [show bits (run T s) i = classicWord.take i from hpre ⟨i, List.mem_range.1 hi⟩]
    exact (pi_eq_iff_kappa _ _).2 hk

/-! ## The odd half -/

/-- A point of G′ is in `K′` exactly when its representatives are even motions. -/
theorem pi_mem_K'_iff (m : Motion) : π m ∈ K' ↔ m ∈ K := by
  rw [← Subgroup.mem_comap, comap_K']

/-- **The other half of G′ is the image of the odd motions.** -/
theorem odd_half : π '' {m | m ∉ K} = (K' : Set G')ᶜ := by
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact fun h => hm ((pi_mem_K'_iff m).1 h)
  · intro hx
    refine ⟨Quotient.out x, fun h => hx ?_, pi_out x⟩
    rw [← pi_out x]; exact (pi_mem_K'_iff _).2 h

instance : Finite G' := Nat.finite_of_card_ne_zero (by rw [card_Gprime]; decide)

/-- **The odd half also has 16 elements.** -/
theorem card_odd_half : ((K' : Set G')ᶜ).ncard = 16 := by
  rw [Set.ncard_compl, card_Gprime, card_K']

/-- The odd half is not a subgroup: it does not contain the identity. -/
theorem one_not_odd : (1 : G') ∉ (K' : Set G')ᶜ := fun h => h K'.one_mem

/-- Two motions a walk can never produce: a bare quarter-turn, and a unit sideways shift. -/
theorem quarter_turn_odd : (⟨1, 0⟩ : Motion) ∉ K := by rw [mem_K_iff]; decide
theorem unit_shift_odd : (⟨0, (1, 0)⟩ : Motion) ∉ K := by rw [mem_K_iff]; decide

/-! ## Absolute frames -/

/-- The ant's absolute frame as a motion: from the origin facing north to where it is now. -/
def frameMotion (s : State) : Motion := ⟨s.heading, s.pos⟩

/-- `χ` of the absolute frame is the parity invariant `x + y + heading` of
`Lpl/Unbounded.lean`. -/
theorem chiAdd_frame (s : State) : chiAdd (frameMotion s) = par s := by
  simp only [chiAdd, frameMotion, par]; rw [add_comm]; rfl

/-- After `n` steps, the absolute frame is the starting frame times the walk. -/
theorem frameMotion_run (s : State) (n : ℕ) :
    frameMotion (run n s) = frameMotion s * walk s n := by
  have h := frame_run n s
  simp only [State.frame, act, Prod.mk.injEq] at h
  exact Motion.ext h.2 h.1

/-- **The ant's absolute frame stays in the half it started in, forever.** -/
theorem frame_half (s : State) (n : ℕ) :
    frameMotion (run n s) ∈ K ↔ frameMotion s ∈ K := by
  rw [frameMotion_run]
  exact ⟨fun h => by simpa using mul_mem h (inv_mem (walk_mem_K s n)),
    fun h => mul_mem h (walk_mem_K s n)⟩

/-- The seed starts at the origin facing west: an odd frame. -/
theorem seed_frame_odd : frameMotion seed ∉ K := by
  rw [mem_K_iff, show frameMotion seed = ⟨3, (0, 0)⟩ from rfl]; decide

/-- **So the seed's ant lives in the odd half of G′ for ever**, while its walk (measured from
its own start) stays in the even half. -/
theorem seed_frames_odd (n : ℕ) : π (frameMotion (run n seed)) ∉ K' := by
  rw [pi_mem_K'_iff, frame_half]; exact seed_frame_odd

end Ant
