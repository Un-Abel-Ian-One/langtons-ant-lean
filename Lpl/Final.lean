import Lpl.JoinProofs
import Lpl.EncProg
import Lpl.DerivComplete

/-!
# Langton's ant checks derivations

The branching program for derivations of `φ` (`encProgram φ`, `Lpl/EncProg.lean`), compiled with
join trees (`joinTree`), is a layout for Langton's ant. **`ant_checks`**: for every size and every
formula `φ`, and every input (the bits of a candidate derivation), the ant, started on the layout
with the input's switch cells set, ends as the head of **sink 1** if the input encodes a
derivation of `φ` and of **sink 0** otherwise, on that head's whole road (and then runs away on a
highway). The two heads are 500 lanes apart (`sinkHeads_ne`).

* **`ant_sound`**: if the ant ends at sink 1, then `φ` is provable;
* **`ant_complete`**: every derivation of `φ` (of width `w ≥ 3`) has an input, its encoding, on
  which the ant ends at sink 1.

Beyond the standard axioms, only fixed facts about the gadgets are computed (the turns, the merges,
the node and the sink, each in its own frame); nothing about the program, the formula or the input.
-/

namespace Ant

namespace Auto

variable (A : Auto)

theorem toProgram_level_length {l : ℕ} (hl : l < A.toProgram.levels.length) :
    (A.toProgram.levels.getD l []).length = A.W := by
  simp only [toProgram] at hl ⊢
  rcases Nat.lt_or_ge l A.steps.length with h | h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using h)]
    have : l - A.steps.length = 0 := by
      simp only [List.length_append, List.length_map, List.length_singleton] at hl; omega
    simp [this]

/-- **The automaton's program**: level 0 has a node and every successor exists. -/
theorem toProgram_ok (hc : A.Closed) (h0 : 0 < A.W) :
    0 < A.toProgram.width 0 ∧ ∀ l < A.toProgram.levels.length,
      ∀ x ∈ Program.tgts (A.toProgram.levels.getD l []), x < A.toProgram.width (l + 1) := by
  have hlen := A.toProgram_levels
  have hw : ∀ l < A.toProgram.levels.length, A.toProgram.width l = A.W := fun l hl => by
    rw [Program.width, Program.ite_pos' hl, A.toProgram_level_length hl]
  refine ⟨by rw [hw 0 (by omega)]; exact h0, fun l hl x hx => ?_⟩
  simp only [Program.tgts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨s, hs, hx⟩ := hx
  rcases Nat.lt_or_ge l A.steps.length with h | h
  · rw [hw (l + 1) (by omega)]
    simp only [toProgram] at hs
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h),
      List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some,
      List.mem_map] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    rw [List.mem_range] at hs'
    have hm := List.getElem_mem h
    rcases hx with rfl | rfl
    · exact hc _ hm s' hs' true
    · exact hc _ hm s' hs' false
  · have hl' : l = A.steps.length := by omega
    have hW : A.toProgram.width (l + 1) = 2 := by
      simp [Program.width, hl', toProgram]
    rw [hW]
    simp only [toProgram] at hs
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hl']),
      show l - (A.steps.map _).length = 0 by simp [hl'], List.getElem?_singleton] at hs
    simp only [↓reduceIte, Option.getD_some, List.mem_map] at hs
    obtain ⟨s', -, rfl⟩ := hs
    split_ifs at hx <;> rcases hx with rfl | rfl <;> norm_num

end Auto

namespace Dims

variable (d : Dims)

theorem encProgram_ok (φ : Form) :
    0 < (d.encProgram φ).width 0 ∧ ∀ l < (d.encProgram φ).levels.length,
      ∀ x ∈ Program.tgts ((d.encProgram φ).levels.getD l []),
        x < (d.encProgram φ).width (l + 1) :=
  (RegProg.toAuto (2 ^ d.w) (d.encCmds φ)).toProgram_ok (RegProg.closed_toAuto _)
    (by simp [RegProg.toAuto])

/-- The layout that checks derivations of `φ`: the branching program with join trees. -/
def antProgram (φ : Form) : Program := Program.joinTree (d.encProgram φ)

/-- The head the ant leaves sink `s` as. -/
def sinkOut (φ : Form) (s : ℕ) : Motion :=
  Program.sinkHead ((d.antProgram φ).frame (d.antProgram φ).levels.length s)

/-- **Langton's ant checks derivations**: on the layout for `φ`, for every input, the ant ends as
the head of sink 1 if the input encodes a derivation of `φ`, and of sink 0 otherwise, on that
head's whole road. -/
theorem ant_checks (hw3 : 3 ≤ d.w) (φ : Form) (xs : List Bool) :
    let s := if d.encCheckFor (fun n => xs.getD n false) φ then 1 else 0
    Known (onRoad (d.sinkOut φ s)) (seed.move (d.sinkOut φ s))
      (run (routeTime ((d.antProgram φ).route xs)) ((d.antProgram φ).start xs)) := by
  obtain ⟨h0, hr⟩ := d.encProgram_ok φ
  have h := Program.reads_joinTree (d.encProgram φ) h0 hr xs
  rw [d.encProgram_eval hw3 φ xs] at h
  exact h

/-- **And then it runs away on a highway.** -/
theorem ant_highway (φ : Form) (xs : List Bool) :
    IsHighway (run (routeTime ((d.antProgram φ).route xs)) ((d.antProgram φ).start xs)) 0 104 := by
  obtain ⟨h0, hr⟩ := d.encProgram_ok φ
  exact Program.highway_wf _ (Program.joinTree_wellFormed _ hr h0) xs

/-- The two sinks' heads differ: where the ant ends tells the answer. -/
theorem sinkHeads_ne (φ : Form) : d.sinkOut φ 0 ≠ d.sinkOut φ 1 := by
  intro h
  have h0 := (d.antProgram φ).frame_mul (d.antProgram φ).levels.length 0 (Program.sinkHead 1)
  have h1 := (d.antProgram φ).frame_mul (d.antProgram φ).levels.length 1 (Program.sinkHead 1)
  simp only [sinkOut, Program.sinkHead_frame] at h
  rw [h] at h0
  omega

/-- **Soundness**: if the ant ends at sink 1, then `φ` is provable. -/
theorem ant_sound (hw3 : 3 ≤ d.w) (φ : Form) (xs : List Bool)
    (h : (d.encProgram φ).eval xs = 1) : Provable φ := by
  rw [d.encProgram_eval hw3 φ xs] at h
  split_ifs at h with hc
  · exact d.encCheckFor_provable _ hc

end Dims

/-- **Completeness**: every derivation of `φ` of width `w ≥ 3` has an input, its encoding, on which
the ant ends at sink 1. -/
theorem ant_complete {w : ℕ} {dv : List (Form × Just)} (hw3 : 3 ≤ w) (hf : Fits w dv)
    (hd : checkDeriv [] dv = true) (hne : dv ≠ []) {φ : Form} (hlast : (dv.getLast hne).1 = φ) :
    ∃ xs : List Bool,
      Known (onRoad ((derivDims w dv).sinkOut φ 1)) (seed.move ((derivDims w dv).sinkOut φ 1))
        (run (routeTime (((derivDims w dv).antProgram φ).route xs))
          (((derivDims w dv).antProgram φ).start xs)) := by
  refine ⟨(derivDims w dv).encode ((derivTable dv).map (nodeOf (derivTable dv)))
    (dv.map (lineOf (derivTable dv))), ?_⟩
  have h := (derivDims w dv).ant_checks hw3 φ ((derivDims w dv).encode
    ((derivTable dv).map (nodeOf (derivTable dv))) (dv.map (lineOf (derivTable dv))))
  have hc := encCheckFor_complete hf hd hne hlast
  simp only at h
  rwa [show (fun n => ((derivDims w dv).encode ((derivTable dv).map (nodeOf (derivTable dv)))
    (dv.map (lineOf (derivTable dv)))).getD n false) = derivBits w dv from rfl, hc] at h

end Ant
