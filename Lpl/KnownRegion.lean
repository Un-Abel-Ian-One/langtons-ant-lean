import Lpl.Paths

/-!
# Heads on a known region

A head (`IsHeadE`, `Lpl/Paths.lean`) is a state whose whole half-plane ahead looks like the
moved seed plus some extra cells. That suits gadgets that keep going forward, but not a gadget
whose exit runs back across its entry line, like the **conveyor**: a highway that hits an old
highway trail at a right angle is carried back along it and leaves in the opposite direction.
Highways hitting the trail at different points leave on the very same walk, so a trail **merges**
routes (`tools/merge_gadget.py`), the building block of a branching-program compiler. Its exit
half-plane, though, contains the roads the routes came in on.

Here the half-plane gives way to any **known region** `U`: `Known U M s` says that on `U` the
state `s` looks exactly like a model state `M` (same position and heading). Then:

* **`Known.gadget`**: if the model's run reads only cells of `U` for `T` steps, and at the end
  agrees on a smaller region `U'` with a new model `M'`, the real run does too. Both conditions
  are finite facts about the model (`known_of_check` decides the second).
* **`Known.highway`**: if the model is the moved seed plus extras, its road stays in `U` forever
  and the extras avoid the road, the ant runs away on a highway.
* **`Known.move`**: known regions move with G, so a gadget proved at one place works anywhere.
* **`IsHeadE.known`**: every head with extras is a head on the known region of its half-plane.

Standard axioms only.
-/

namespace Ant

/-- **A head on a known region**: on `U`, the state `s` looks exactly like the model `M`, with
the ant at the same place and heading. -/
abbrev Known (U : Pos → Prop) (M s : State) : Prop := ShiftedCopy U 0 M s

/-- A head with extras is a head on the known region of its half-plane. -/
theorem IsHeadE.known {g : Motion} {E : Finset Pos} {s : State} (h : IsHeadE g E s) :
    Known (headHalf g) ((seed.move g).addBlack E) s := h

/-- **Known regions move with G**: moving the model, the state and the region by `h`. -/
theorem Known.move {U : Pos → Prop} {M s : State} (hs : Known U M s) (h : Motion) :
    Known (fun q => U (h⁻¹.apply q)) (M.move h) (s.move h) := by
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · show h.apply s.pos = h.apply M.pos + 0
    rw [hs.pos, add_zero, add_zero]
  · show s.heading + h.rot = M.heading + h.rot
    rw [hs.heading]
  · rw [add_zero]
    have e := hs.agree _ hq
    rw [add_zero] at e
    have h1 := color_move h s (h⁻¹.apply q)
    have h2 := color_move h M (h⁻¹.apply q)
    rw [Motion.apply_inv] at h1 h2
    rw [h1, h2, e]

/-- Knowing a state on `U`, one knows it on every part of `U`. -/
theorem Known.mono {U U' : Pos → Prop} {M s : State} (h : Known U M s) (hU : ∀ q, U' q → U q) :
    Known U' M s :=
  ShiftedCopy.mono h hU

/-- **A gadget step.** If the model's run reads only cells of `U` for `T` steps, and at the end
the model agrees on `U' ⊆ U` with a new model `M'`, then so does the real state. -/
theorem Known.gadget {U U' : Pos → Prop} {M M' s : State} (hs : Known U M s) (T : ℕ)
    (hreads : ∀ i < T, U (run i M).pos) (hfin : Known U' M' (run T M)) (hsub : ∀ q, U' q → U q) :
    Known U' M' (run T s) := by
  have h1 := ((ShiftedCopy.run T hs hreads).2).mono hsub
  have h2 := ShiftedCopy.trans hfin h1 (by simp)
  simpa using h2

/-- **Agreement of two finite states on a region is a finite check**: it suffices to compare
the cells that are black in either. -/
theorem known_of_check {U : Pos → Prop} {A B : State} (hp : B.pos = A.pos)
    (hh : B.heading = A.heading)
    (hb : ∀ q ∈ A.black ∪ B.black, U q → (q ∈ A.black ↔ q ∈ B.black)) : Known U A B := by
  refine ⟨by rw [hp, add_zero], hh, fun q hq => ?_⟩
  rw [add_zero]
  by_cases hq' : q ∈ A.black ∪ B.black
  · have := hb q hq' hq
    unfold State.color
    by_cases hA : q ∈ A.black
    · simp [hA, this.1 hA]
    · simp [hA, show q ∉ B.black from fun h => hA (this.2 h)]
  · simp only [Finset.mem_union, not_or] at hq'
    unfold State.color
    simp [hq'.1, hq'.2]

/-- **The final highway on a known region.** If on `U` the state looks like the moved seed plus
extras, the seed's road stays in `U` forever and the extras avoid it, the ant runs away on a
highway of period 104. -/
theorem Known.highway {g : Motion} {U : Pos → Prop} {E : Finset Pos} {s : State}
    (hs : Known U ((seed.move g).addBlack E) s) (hroad : ∀ n, g.apply (run n seed).pos ∉ E)
    (hU : ∀ n, U (g.apply (run n seed).pos)) : IsHighway s 0 104 := by
  have hposM : ∀ n, (run n (seed.move g)).pos = g.apply (run n seed).pos := by
    intro n; rw [run_move]; rfl
  have hrunM : ∀ n, run n ((seed.move g).addBlack E) = (run n (seed.move g)).addBlack E :=
    fun n => run_addBlack n _ E (fun i _ => by rw [hposM]; exact hroad i)
  have hreads : ∀ n, U (run n ((seed.move g).addBlack E)).pos := by
    intro n
    rw [hrunM]
    show U (run n (seed.move g)).pos
    rw [hposM]; exact hU n
  have hbit : ∀ n, readBit s n = readBit (seed.move g) n := by
    intro n
    have h := (ShiftedCopy.run n hs (fun i _ => hreads i)).2
    unfold readBit bit
    rw [h.pos, add_zero]
    have e := h.agree _ (hreads n)
    rw [add_zero] at e
    rw [e, hrunM, color_addBlack]
    have : (run n (seed.move g)).pos ∉ E := by rw [hposM]; exact hroad n
    simp only [State.addBlack, this, ite_false]
  have hH := (IsHead.highway (ShiftedCopy.refl (headHalf g) (seed.move g))).1
  exact ⟨hH.1, fun n hn => by rw [hbit, hbit]; exact hH.2 n hn⟩

end Ant
