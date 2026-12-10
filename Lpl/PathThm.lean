import Lpl.Paths

/-!
# Gadgets at any head, and a turn that carries cells along

* `turnE2`: like `turnE`, but cells left behind the input line that lie in the output
  half-plane (for example, a sibling branch's cells) are carried along as extras instead of
  being forbidden.
* `straightE_at`, `turnE2_at`: the gadget lemmas for heads at any `g ∈ G` (move to the
  identity by `g⁻¹`, apply the lemma, move back by `g`).
-/

namespace Ant

/-! ## Inverses -/

theorem Motion.apply_inv_left (g : Motion) (q : Pos) : g⁻¹.apply (g.apply q) = q := by
  rw [← Motion.apply_mul, inv_mul_cancel, Motion.apply_one]

theorem State.move_inv (g : Motion) (s : State) : (s.move g⁻¹).move g = s := by
  rw [← State.move_mul, mul_inv_cancel, State.move_one]

theorem image_image_inv (g : Motion) (E : Finset Pos) :
    (E.image g⁻¹.apply).image g.apply = E := by
  rw [Finset.image_image]
  have : g.apply ∘ g⁻¹.apply = id := funext fun q => Motion.apply_inv g q
  rw [this, Finset.image_id]

theorem mem_image_inv {g : Motion} {E : Finset Pos} {q : Pos} :
    q ∈ E.image g⁻¹.apply ↔ g.apply q ∈ E := by
  constructor
  · rintro hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hq
    rwa [Motion.apply_inv]
  · intro hq
    exact Finset.mem_image.2 ⟨g.apply q, hq, Motion.apply_inv_left g q⟩

theorem headHalf_at (g : Motion) (q : Pos) : headHalf g (g.apply q) ↔ headHalf 1 q := by
  have := headHalf_mul g 1 q
  rwa [mul_one] at this

/-- Move a head at `g` to the identity. -/
theorem IsHeadE.toOne {g : Motion} {E : Finset Pos} {s : State} (hs : IsHeadE g E s) :
    IsHeadE 1 (E.image g⁻¹.apply) (s.move g⁻¹) := by
  have := hs.move g⁻¹
  rwa [inv_mul_cancel] at this

/-! ## Straight road at any head -/

theorem straightE_at (g : Motion) (k : ℕ) {E : Finset Pos} {s : State} (hs : IsHeadE g E s)
    (hE : ∀ i < k * 104, g.apply (run i seed).pos ∉ E) :
    IsHeadE (g * ⟨0, k • seedShift⟩) E (run (k * 104) s) := by
  have h0 := straightE k hs.toOne (fun i hi hm => hE i hi (mem_image_inv.1 hm))
  have h1 := h0.move g
  rwa [image_image_inv, ← run_move, State.move_inv] at h1

/-! ## A turn that carries cells along -/

/-- **A turn gadget with extras, carrying cells from behind.** As `turnE`, but cells of `s`
behind the input line that lie in the output half-plane become extras of the output head. -/
theorem turnE2 (c : Pos) (T' : ℕ) (g₀ : Motion) {E : Finset Pos} {s : State}
    (hs : IsHeadE 1 (insert c E) s)
    (hreads : ∀ q ∈ traj (seed.addBlack {c}) T', 0 ≤ dot q seedShift)
    (hblack : ∀ q ∈ (seed.addBlack {c}).black, 0 ≤ dot q seedShift)
    (hnf : IsHead g₀ (run T' (seed.addBlack {c})))
    (hEreads : ∀ i < T', (run i (seed.addBlack {c})).pos ∉ E)
    (hE1 : ∀ e ∈ E, headHalf 1 e) :
    IsHeadE g₀ (E ∪ s.black.filter (fun q => ¬ headHalf 1 q ∧ headHalf g₀ q)) (run T' s) := by
  set F := s.black.filter (fun q => ¬ headHalf 1 q ∧ headHalf g₀ q) with hF
  have hFout : ∀ q ∈ F, ¬ headHalf 1 q := fun q hq => (Finset.mem_filter.1 hq).2.1
  -- on the input half-plane: the real state is `(seed + c) + E`
  have hsA : ShiftedCopy (headHalf 1) 0 ((seed.addBlack {c}).addBlack E) s := by
    unfold IsHeadE at hs
    rw [State.move_one] at hs
    refine ⟨?_, ?_, fun q hq => ?_⟩
    · rw [hs.pos]; simp only [State.addBlack_pos]
    · rw [hs.heading]; simp only [State.addBlack_heading]
    · rw [hs.agree q hq, color_addBlack, color_addBlack, color_addBlack]
      by_cases h1 : q ∈ E <;> by_cases h2 : q = c <;> simp [h1, h2]
  let U : Pos → Prop := fun q => headHalf 1 q ∨ headHalf g₀ q
  have hC : ShiftedCopy U 0 (((seed.addBlack {c}).addBlack E).addBlack F) s := by
    refine ⟨by rw [hsA.pos]; simp only [State.addBlack_pos],
      by rw [hsA.heading]; simp only [State.addBlack_heading], fun q hq => ?_⟩
    rw [add_zero, color_addBlack]
    by_cases h1 : headHalf 1 q
    · have hqF : q ∉ F := fun hm => hFout q hm h1
      simp only [hqF, ite_false]
      have := hsA.agree q h1
      rwa [add_zero] at this
    · have h2 : headHalf g₀ q := hq.resolve_left h1
      have hA0 : q ∉ ((seed.addBlack {c}).addBlack E).black := by
        intro hm
        simp only [State.addBlack, Finset.mem_union] at hm
        rcases hm with hm | hm
        · exact h1 ((headHalf_one q).2 (hblack q (by simpa [State.addBlack, or_comm] using hm)))
        · exact h1 (hE1 q hm)
      by_cases hqF : q ∈ F
      · simp only [hqF, ite_true]
        have : q ∈ s.black := (Finset.mem_filter.1 hqF).1
        simp [State.color, this]
      · simp only [hqF, ite_false]
        have hs0 : q ∉ s.black := fun hm => hqF (Finset.mem_filter.2 ⟨hm, h1, h2⟩)
        simp only [State.color, hA0, hs0, ite_false]
  have hrunA : ∀ n ≤ T', run n (((seed.addBlack {c}).addBlack E).addBlack F) =
      ((run n (seed.addBlack {c})).addBlack E).addBlack F := by
    intro n hn
    rw [run_addBlack n _ F, run_addBlack n _ E (fun i hi => hEreads i (by omega))]
    intro i hi hm
    rw [run_addBlack i _ E (fun j hj => hEreads j (by omega)), State.addBlack_pos] at hm
    exact hFout _ hm ((headHalf_one _).2 (hreads _ (mem_traj (by omega))))
  have hT := (ShiftedCopy.run T' hC (fun i hi => by
    rw [hrunA i hi.le]
    exact Or.inl ((headHalf_one _).2 (hreads _ (mem_traj hi))))).2
  rw [hrunA _ le_rfl] at hT
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · rw [hT.pos, add_zero, add_zero]
    simp only [State.addBlack_pos]
    rw [hnf.pos, add_zero]
  · rw [hT.heading]
    simp only [State.addBlack_heading]
    rw [hnf.heading]
  · rw [add_zero]
    have e1 := hT.agree q (Or.inr hq)
    rw [add_zero] at e1
    rw [e1, color_addBlack, color_addBlack, color_addBlack]
    by_cases hqF : q ∈ F
    · simp [hqF]
    by_cases hqE : q ∈ E
    · simp [hqE]
    simp only [hqF, hqE, ite_false, Finset.mem_union, or_self]
    have e2 := hnf.agree q hq
    rwa [add_zero] at e2

/-! ## A turn at any head -/

theorem turnE2_at (g : Motion) (c : Pos) (T' : ℕ) (g₀ : Motion) {E : Finset Pos} {s : State}
    (hs : IsHeadE g (insert (g.apply c) E) s)
    (hreads : ∀ q ∈ traj (seed.addBlack {c}) T', 0 ≤ dot q seedShift)
    (hblack : ∀ q ∈ (seed.addBlack {c}).black, 0 ≤ dot q seedShift)
    (hnf : IsHead g₀ (run T' (seed.addBlack {c})))
    (hEreads : ∀ i < T', g.apply (run i (seed.addBlack {c})).pos ∉ E)
    (hE1 : ∀ e ∈ E, headHalf g e) :
    IsHeadE (g * g₀)
      (E ∪ s.black.filter (fun q => ¬ headHalf g q ∧ headHalf (g * g₀) q)) (run T' s) := by
  have hs0 := hs.toOne
  rw [Finset.image_insert, Motion.apply_inv_left] at hs0
  have h0 := turnE2 c T' g₀ hs0 hreads hblack hnf
    (fun i hi hm => hEreads i hi (mem_image_inv.1 hm))
    (fun e he => by
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
      rw [← headHalf_at g, Motion.apply_inv]; exact hE1 e' he')
  have h1 := h0.move g
  rw [← run_move, State.move_inv, Finset.image_union, image_image_inv] at h1
  convert h1 using 2
  ext q
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hq, h1q, h2q⟩
    refine ⟨g⁻¹.apply q, ⟨?_, ?_, ?_⟩, Motion.apply_inv g q⟩
    · simp only [State.move, Finset.mem_image]
      exact ⟨q, hq, rfl⟩
    · rwa [← headHalf_at g, Motion.apply_inv]
    · rwa [← headHalf_mul g g₀, Motion.apply_inv]
  · rintro ⟨q₀, ⟨hq₀, h1q, h2q⟩, rfl⟩
    simp only [State.move, Finset.mem_image] at hq₀
    obtain ⟨q, hq, rfl⟩ := hq₀
    rw [Motion.apply_inv]
    refine ⟨hq, ?_, ?_⟩
    · rwa [← headHalf_at g, Motion.apply_inv] at h1q
    · rwa [← headHalf_mul g g₀, Motion.apply_inv] at h2q

/-! ## Following the model -/

/-- A cell the ant never stands on keeps its colour. -/
theorem color_run_unvisited (n : ℕ) (s : State) (q : Pos) (h : ∀ i < n, (run i s).pos ≠ q) :
    (run n s).color q = s.color q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ', color_step_other _ _ (fun e => h n (by omega) e.symm),
      ih (fun i hi => h i (by omega))]

/-- While the real state agrees with a moved model wherever the model reads, and the extras are
never stepped on, the real ant stands exactly where the moved model's ant stands. -/
theorem positions_follow (M : State) (g : Motion) (E : Finset Pos) (U : Pos → Prop) {s : State}
    (n : ℕ) (hcopy : ShiftedCopy U 0 ((M.move g).addBlack E) s)
    (hreads : ∀ i < n, U (g.apply (run i M).pos))
    (hE : ∀ i < n, g.apply (run i M).pos ∉ E) :
    ∀ i ≤ n, (run i s).pos = g.apply (run i M).pos := by
  intro i hi
  have hrun : run i ((M.move g).addBlack E) = (run i (M.move g)).addBlack E :=
    run_addBlack i _ E (fun j hj => by rw [run_move]; exact hE j (by omega))
  have h := (ShiftedCopy.run i hcopy (fun j hj => by
    rw [run_addBlack j _ E (fun l hl => by rw [run_move]; exact hE l (by omega)),
      State.addBlack_pos, run_move]
    exact hreads j (by omega))).2
  rw [h.pos, add_zero, hrun, State.addBlack_pos, run_move]
  rfl

/-- The colours of a head with extras depend only on extras inside its half-plane. -/
theorem IsHeadE.filter {g : Motion} {E : Finset Pos} {s : State} (hs : IsHeadE g E s) :
    IsHeadE g (E.filter (headHalf g)) s := by
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · rw [hs.pos]; simp only [State.addBlack_pos]
  · rw [hs.heading]; simp only [State.addBlack_heading]
  · rw [hs.agree q hq, color_addBlack, color_addBlack]
    simp [Finset.mem_filter, hq]

/-! ## The path invariant -/

/-- **The path invariant.** `s` is a head at `g` with extras `E`; the remaining switch cells `K`
are among the extras and lie ahead; the extras lie in the junk set `J`; and every black cell
behind the line is junk. -/
def Inv (g : Motion) (J K : Finset Pos) (s : State) : Prop :=
  ∃ E, K ⊆ E ∧ E ⊆ J ∧ IsHeadE g E s ∧ (∀ q ∈ K, headHalf g q) ∧
    ∀ q ∈ s.black, ¬ headHalf g q → q ∈ J

/-- The junk a straight stretch of `k` periods may leave behind the new line. -/
def junkStraight (g : Motion) (k : ℕ) : Finset Pos :=
  ((seed.black ∪ (traj seed (k * 104)).toFinset).image g.apply).filter
    (fun q => ¬ headHalf (g * ⟨0, k • seedShift⟩) q)

/-- **Straight road preserves the invariant**, provided the junk is off the road and the
remaining switch cells are ahead of the new line. -/
theorem Inv.straight {g : Motion} {J K : Finset Pos} {s : State} (h : Inv g J K s) (k : ℕ)
    (hroad : ∀ i < k * 104, g.apply (run i seed).pos ∉ J)
    (hK : ∀ q ∈ K, headHalf (g * ⟨0, k • seedShift⟩) q) :
    Inv (g * ⟨0, k • seedShift⟩) (J ∪ junkStraight g k) K (run (k * 104) s) := by
  obtain ⟨E, hKE, hEJ, hs, -, hbehind⟩ := h
  have hEroad : ∀ i < k * 104, g.apply (run i seed).pos ∉ E := fun i hi hm => hroad i hi (hEJ hm)
  refine ⟨E, hKE, hEJ.trans Finset.subset_union_left, straightE_at g k hs hEroad, hK,
    fun q hq hbeh => ?_⟩
  -- where the real ant has stood
  have hpos := positions_follow seed g E (headHalf g) (k * 104) hs
    (fun i _ => (headHalf_at g _).2 ((headHalf_one _).2 (seed_ahead i))) hEroad
  rcases black_subset _ _ q hq with h0 | h0
  · by_cases hH : headHalf g q
    · -- ahead of the old line: pattern or extra
      have hc := hs.agree q hH
      rw [add_zero, color_addBlack] at hc
      have hq1 : s.color q = 1 := by simp [State.color, h0]
      by_cases hqE : q ∈ E
      · exact Finset.mem_union_left _ (hEJ hqE)
      · simp only [hqE, ite_false] at hc
        have : q ∈ (seed.move g).black := by
          by_contra hn
          have h1 : s.color q = 1 := hq1
          rw [hc] at h1
          simp only [State.color, hn, ite_false] at h1
          exact one_ne_zero₂ h1.symm
        simp only [State.move, Finset.mem_image] at this
        obtain ⟨q₀, hq₀, rfl⟩ := this
        exact Finset.mem_union_right _ (Finset.mem_filter.2
          ⟨Finset.mem_image.2 ⟨q₀, Finset.mem_union_left _ hq₀, rfl⟩, hbeh⟩)
    · exact Finset.mem_union_left _ (hbehind q h0 hH)
  · obtain ⟨i, hi, rfl⟩ := mem_traj_iff.1 h0
    rw [hpos i hi.le] at hbeh ⊢
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2
      ⟨_, Finset.mem_union_right _ (List.mem_toFinset.2 (mem_traj hi)), rfl⟩, hbeh⟩)

/-- The junk a turn gadget (switch cell `c`, `T'` steps, output head `g₀`) may leave behind
the new line. -/
def junkTurn (g : Motion) (c : Pos) (T' : ℕ) (g₀ : Motion) : Finset Pos :=
  (((seed.addBlack {c}).black ∪ (traj (seed.addBlack {c}) T').toFinset).image g.apply).filter
    (fun q => ¬ headHalf (g * g₀) q)

/-- **A turn preserves the invariant**, provided the switch cell is one of the remaining switch
cells, the other junk is off the collision, and the remaining switch cells are ahead of the
new line. -/
theorem Inv.turn {g : Motion} {J K : Finset Pos} {s : State} (h : Inv g J K s)
    (c : Pos) (T' : ℕ) (g₀ : Motion)
    (hreads : ∀ q ∈ traj (seed.addBlack {c}) T', 0 ≤ dot q seedShift)
    (hblack : ∀ q ∈ (seed.addBlack {c}).black, 0 ≤ dot q seedShift)
    (hnf : IsHead g₀ (run T' (seed.addBlack {c})))
    (hcK : g.apply c ∈ K)
    (hroad : ∀ i < T', g.apply (run i (seed.addBlack {c})).pos ∉ J.erase (g.apply c))
    (hK' : ∀ q ∈ K.erase (g.apply c), headHalf (g * g₀) q) :
    Inv (g * g₀) (J ∪ junkTurn g c T' g₀) (K.erase (g.apply c)) (run T' s) := by
  obtain ⟨E, hKE, hEJ, hs, hKH, hbehind⟩ := h
  set sw := g.apply c with hsw
  have hsw₁ : sw ∈ E.filter (headHalf g) := Finset.mem_filter.2 ⟨hKE hcK, hKH _ hcK⟩
  set E₂ := (E.filter (headHalf g)).erase sw with hE₂
  have hs₂ : IsHeadE g (insert sw E₂) s := by
    rw [hE₂, Finset.insert_erase hsw₁]; exact hs.filter
  have hE₂J : ∀ e ∈ E₂, e ∈ J.erase sw := by
    intro e he
    obtain ⟨hne, he'⟩ := Finset.mem_erase.1 he
    exact Finset.mem_erase.2 ⟨hne, hEJ (Finset.mem_filter.1 he').1⟩
  have hEreads : ∀ i < T', g.apply (run i (seed.addBlack {c})).pos ∉ E₂ :=
    fun i hi hm => hroad i hi (hE₂J _ hm)
  have hE1 : ∀ e ∈ E₂, headHalf g e :=
    fun e he => (Finset.mem_filter.1 (Finset.mem_of_mem_erase he)).2
  have hout := turnE2_at g c T' g₀ hs₂ hreads hblack hnf hEreads hE1
  refine ⟨_, ?_, ?_, hout, hK', fun q hq hbeh => ?_⟩
  · intro q hq
    obtain ⟨hne, hqK⟩ := Finset.mem_erase.1 hq
    exact Finset.mem_union_left _
      (Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨hKE hqK, hKH _ hqK⟩⟩)
  · intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase (hE₂J q hq))
    · obtain ⟨hqs, hnot, -⟩ := Finset.mem_filter.1 hq
      exact Finset.mem_union_left _ (hbehind q hqs hnot)
  · -- where the real ant has stood during the collision
    have hcopy : ShiftedCopy (headHalf g) 0 (((seed.addBlack {c}).move g).addBlack E₂) s := by
      refine ⟨?_, ?_, fun x hx => ?_⟩
      · rw [hs₂.pos]; simp only [State.addBlack_pos, State.move]
      · rw [hs₂.heading]; simp only [State.addBlack_heading, State.move]
      · rw [hs₂.agree x hx, State.addBlack_move, color_addBlack, color_addBlack, color_addBlack]
        by_cases h1 : x ∈ E₂ <;> by_cases h2 : x = sw <;> simp [h1, h2, hsw]
    have hpos := positions_follow (seed.addBlack {c}) g E₂ (headHalf g) T' hcopy
      (fun i hi => (headHalf_at g _).2 ((headHalf_one _).2 (hreads _ (mem_traj hi)))) hEreads
    rcases black_subset _ _ q hq with h0 | h0
    · by_cases hH : headHalf g q
      · have hc := hs.agree q hH
        rw [add_zero, color_addBlack] at hc
        have hq1 : s.color q = 1 := by simp [State.color, h0]
        by_cases hqE : q ∈ E
        · exact Finset.mem_union_left _ (hEJ hqE)
        · simp only [hqE, ite_false] at hc
          have : q ∈ (seed.move g).black := by
            by_contra hn
            have h1 : s.color q = 1 := hq1
            rw [hc] at h1
            simp only [State.color, hn, ite_false] at h1
            exact one_ne_zero₂ h1.symm
          simp only [State.move, Finset.mem_image] at this
          obtain ⟨q₀, hq₀, rfl⟩ := this
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨q₀, Finset.mem_union_left _ (by simp [State.addBlack, hq₀]), rfl⟩, hbeh⟩)
      · exact Finset.mem_union_left _ (hbehind q h0 hH)
    · obtain ⟨i, hi, rfl⟩ := mem_traj_iff.1 h0
      rw [hpos i hi.le] at hbeh ⊢
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2
        ⟨_, Finset.mem_union_right _ (List.mem_toFinset.2 (mem_traj hi)), rfl⟩, hbeh⟩)

/-- **The end of a path**: if the junk stays off the final road and out of the final pattern,
the ant runs away forever in direction `rotate g.rot (-2, -2)`. -/
theorem Inv.final {g : Motion} {J K : Finset Pos} {s : State} (h : Inv g J K s)
    (hroad : ∀ n, g.apply (run n seed).pos ∉ J) (hdis : ∀ e ∈ J, e ∉ (seed.move g).black) :
    IsHighway s 0 104 ∧ (run 104 s).pos - s.pos = rotate g.rot seedShift := by
  obtain ⟨E, -, hEJ, hs, -, -⟩ := h
  exact hs.highway (fun n hm => hroad n (hEJ hm)) (fun e he => hdis e (hEJ he))

/-! ## Paths -/

/-- The gadgets a path is made of. -/
inductive Gadget
  | straight (k : ℕ)
  | left
  | right

namespace Gadget

/-- Each gadget's group element. -/
def elt : Gadget → Motion
  | straight k => ⟨0, k • seedShift⟩
  | left => gL
  | right => gR

/-- How many steps each gadget takes. -/
def time : Gadget → ℕ
  | straight k => k * 104
  | left => 2599
  | right => 7811

end Gadget

/-- A path's total time. -/
def pathTime : List Gadget → ℕ
  | [] => 0
  | x :: p => x.time + pathTime p

/-- **A path's group element: the product, in G, of its gadgets' elements.** -/
def pathElt (g : Motion) : List Gadget → Motion
  | [] => g
  | x :: p => pathElt (g * x.elt) p

/-- The layout conditions along a path. They mention only the group element `g`, the junk `J`
and the remaining switch cells `K`, never the intermediate states. -/
def PathOK : Motion → Finset Pos → Finset Pos → List Gadget → Prop
  | g, J, _, [] => (∀ n, g.apply (run n seed).pos ∉ J) ∧ (∀ e ∈ J, e ∉ (seed.move g).black)
  | g, J, K, .straight k :: p =>
      (∀ i < k * 104, g.apply (run i seed).pos ∉ J) ∧
      (∀ q ∈ K, headHalf (g * ⟨0, k • seedShift⟩) q) ∧
      PathOK (g * ⟨0, k • seedShift⟩) (J ∪ junkStraight g k) K p
  | g, J, K, .left :: p =>
      g.apply cellL ∈ K ∧
      (∀ i < 2599, g.apply (run i (seed.addBlack {cellL})).pos ∉ J.erase (g.apply cellL)) ∧
      (∀ q ∈ K.erase (g.apply cellL), headHalf (g * gL) q) ∧
      PathOK (g * gL) (J ∪ junkTurn g cellL 2599 gL) (K.erase (g.apply cellL)) p
  | g, J, K, .right :: p =>
      g.apply cellR ∈ K ∧
      (∀ i < 7811, g.apply (run i (seed.addBlack {cellR})).pos ∉ J.erase (g.apply cellR)) ∧
      (∀ q ∈ K.erase (g.apply cellR), headHalf (g * gR) q) ∧
      PathOK (g * gR) (J ∪ junkTurn g cellR 7811 gR) (K.erase (g.apply cellR)) p

theorem IsHighway.of_run {s : State} {m T p : ℕ} (h : IsHighway (run m s) T p) :
    IsHighway s (m + T) p := by
  refine ⟨h.1, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have := h.2 (T + j) (by omega)
  simp only [readBit] at this ⊢
  rw [← run_add, ← run_add] at this
  rw [show m + T + j + p = T + j + p + m by ring, show m + T + j = T + j + m by ring]
  exact this

/-- **The path theorem.** If the invariant holds at the start and the layout conditions hold
along the path, the ant ends on a highway whose direction is given by the product in G of
the path's gadgets. -/
theorem path_correct : ∀ (p : List Gadget) (g : Motion) (J K : Finset Pos) (s : State),
    Inv g J K s → PathOK g J K p →
      IsHighway s (pathTime p) 104 ∧
        (run (pathTime p + 104) s).pos - (run (pathTime p) s).pos =
          rotate (pathElt g p).rot seedShift
  | [], g, J, K, s, h, hp => by
    obtain ⟨hH, hshift⟩ := h.final hp.1 hp.2
    exact ⟨hH, by simpa [pathTime, pathElt, run] using hshift⟩
  | x :: p, g, J, K, s, h, hp => by
    have step : ∀ (g' : Motion) (J' K' : Finset Pos) (n : ℕ),
        Inv g' J' K' (run n s) → PathOK g' J' K' p → x.time = n →
          pathElt g' p = pathElt g (x :: p) →
          IsHighway s (pathTime (x :: p)) 104 ∧
            (run (pathTime (x :: p) + 104) s).pos - (run (pathTime (x :: p)) s).pos =
              rotate (pathElt g (x :: p)).rot seedShift := by
      intro g' J' K' n hinv hok hn helt
      obtain ⟨hH, hshift⟩ := path_correct p g' J' K' (run n s) hinv hok
      refine ⟨by simpa [pathTime, hn] using hH.of_run, ?_⟩
      rw [← helt]
      simp only [pathTime, hn]
      rw [show n + pathTime p + 104 = (pathTime p + 104) + n by ring,
        run_add (pathTime p + 104) n s, show n + pathTime p = pathTime p + n by ring,
        run_add (pathTime p) n s]
      exact hshift
    cases x with
    | straight k =>
      obtain ⟨h1, h2, h3⟩ := hp
      exact step _ _ _ _ (h.straight k h1 h2) h3 rfl rfl
    | left =>
      obtain ⟨h1, h2, h3, h4⟩ := hp
      exact step _ _ _ _ (h.turn cellL 2599 gL modelL_reads (by decide +kernel) modelL_head
        h1 h2 h3) h4 rfl rfl
    | right =>
      obtain ⟨h1, h2, h3, h4⟩ := hp
      exact step _ _ _ _ (h.turn cellR 7811 gR modelR_reads (by decide +kernel) modelR_head
        h1 h2 h3) h4 rfl rfl

/-! ## Starting and finishing a path -/

theorem seed_black_ahead : ∀ q ∈ seed.black, 0 ≤ dot q seedShift := by decide +kernel

/-- **Starting a path**: the seed plus extra cells `X` satisfies the invariant, with all of `X`
as junk and the path's switch cells `K ⊆ X` among the extras. -/
theorem Inv.init (X K : Finset Pos) (hK : K ⊆ X) (hKH : ∀ q ∈ K, headHalf 1 q) :
    Inv 1 X K (seed.addBlack X) := by
  refine ⟨X, hK, le_rfl, ?_, hKH, fun q hq hbeh => ?_⟩
  · unfold IsHeadE
    rw [State.move_one]
    exact ShiftedCopy.refl _ _ |>.mono fun _ _ => trivial
  · simp only [State.addBlack, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact absurd ((headHalf_one q).2 (seed_black_ahead q hq)) hbeh
    · exact hq

/-- **Finishing a path**: if all the junk lies behind the final line, it is off the final road
and out of the final pattern. -/
theorem PathOK.final_of_behind {g : Motion} {J K : Finset Pos} (h : ∀ e ∈ J, ¬ headHalf g e) :
    PathOK g J K [] := by
  refine ⟨fun n hm => h _ hm ((headHalf_at g _).2 ((headHalf_one _).2 (seed_ahead n))),
    fun e he hp => ?_⟩
  simp only [State.move, Finset.mem_image] at hp
  obtain ⟨q₀, hq₀, rfl⟩ := hp
  exact h _ he ((headHalf_at g _).2 ((headHalf_one _).2 (seed_black_ahead q₀ hq₀)))

/-! ## A check that the conditions can be met -/

/-- **The one-bit checker, re-derived from the general path theorem**: the seed plus the
left-turn switch ends on a highway heading `rotate gL.rot (-2, -2)`, which is south-east. -/
theorem one_bit_via_paths :
    IsHighway (seed.addBlack {cellL}) 2599 104 ∧
      (run (2599 + 104) (seed.addBlack {cellL})).pos - (run 2599 (seed.addBlack {cellL})).pos =
        shiftSE := by
  have hinit := Inv.init {cellL} {cellL} le_rfl (by
    intro q hq; rw [Finset.mem_singleton] at hq; subst hq; rw [headHalf_one]; decide)
  have hok : PathOK 1 {cellL} {cellL} [.left] := by
    refine ⟨by simp [Motion.apply_one],
      fun i _ hm => by simp [Motion.apply_one] at hm,
      fun q hq => by simp [Motion.apply_one] at hq,
      PathOK.final_of_behind fun e he => ?_⟩
    rcases Finset.mem_union.1 he with he | he
    · rw [Finset.mem_singleton] at he; subst he
      rw [one_mul]; unfold headHalf; decide
    · exact (Finset.mem_filter.1 he).2
  have h := path_correct [.left] 1 {cellL} {cellL} _ hinit hok
  simp only [pathTime, Gadget.time, pathElt, Gadget.elt, one_mul, add_zero] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  decide

end Ant
