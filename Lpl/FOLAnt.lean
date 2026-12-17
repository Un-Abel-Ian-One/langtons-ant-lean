import Lpl.FOLProg

/-!
# Langton's ant checks first-order derivations

The first-order checker as a register program (`Lpl/FOLProg.lean`), put on the ant by
`Lpl/CmdAnt.lean`. For every size (fields of `w ≥ 3` bits, any numbers of nodes, claims and
lines), every first-order formula `φ` and every input:

* **`fol_ant_decides`**: the ant ends on the head of sink 1 exactly when the input encodes a
  derivation of `φ`, and on the head of sink 0 otherwise (`fol_ant_end_pos`); then it runs away on
  a highway (`fol_ant_highway`);
* **`fol_ant_sound`**: if it ends on the head of sink 1, then `φ` is provable, and so valid: true in
  every structure under every assignment;
* **`fol_ant_complete`**: every provable `φ` has a layout and an input (the encoding of a
  derivation) on which the ant ends on the head of sink 1;
* **`provable_iff_ant`**: `φ` is provable exactly when some layout of width at least 3 has an
  input on which the ant ends on the head of sink 1.

Beyond the standard axioms, these use only the fixed gadget facts of `Lpl/Final.lean`.
-/

namespace Ant

namespace FOL

open RegProg

namespace FDims

variable (d : FDims)

/-- The ant's state after the run on the layout for `φ`, with input `xs`. -/
def antEnd (φ : Formula) (xs : List Bool) : State := cmdEnd (2 ^ d.w) (d.encCmds φ) xs

/-- The head the ant leaves sink `s` as. -/
def sinkOut (φ : Formula) (s : ℕ) : Motion := cmdSinkOut (2 ^ d.w) (d.encCmds φ) s

theorem succeeds_iff (φ : Formula) (xs : List Bool) :
    succeeds (d.encCmds φ) xs = d.encCheckFor (fun n => xs.getD n false) φ :=
  Bool.eq_iff_iff.2 (d.encCmds_block (fun n => xs.getD n false) φ ⟨0, 0, false⟩)

/-- **Where the ant ends**: on the head of sink 1 if the input encodes a derivation of `φ`, and of
sink 0 otherwise. -/
theorem fol_ant_end_pos (hw3 : 3 ≤ d.w) (φ : Formula) (xs : List Bool) :
    (d.antEnd φ xs).pos =
      (d.sinkOut φ (if d.encCheckFor (fun n => xs.getD n false) φ then 1 else 0)).trans := by
  rw [antEnd, sinkOut, cmd_end_pos (Nat.two_pow_pos _) (d.encCmds_ok hw3 φ), succeeds_iff]

/-- **The ant decides**: it ends on the head of sink 1 exactly when the input encodes a
derivation of `φ`. -/
theorem fol_ant_decides (hw3 : 3 ≤ d.w) (φ : Formula) (xs : List Bool) :
    (d.antEnd φ xs).pos = (d.sinkOut φ 1).trans ↔
      d.encCheckFor (fun n => xs.getD n false) φ = true := by
  rw [antEnd, sinkOut, cmd_decides (Nat.two_pow_pos _) (d.encCmds_ok hw3 φ), succeeds_iff]

/-- **And then it runs away on a highway.** -/
theorem fol_ant_highway (φ : Formula) (xs : List Bool) : IsHighway (d.antEnd φ xs) 0 104 :=
  cmd_highway xs

/-- **Soundness, for the ant**: if the ant ends on the head of sink 1, then `φ` is provable, and
true in every structure under every assignment. -/
theorem fol_ant_sound (hw3 : 3 ≤ d.w) (φ : Formula) (xs : List Bool)
    (h : (d.antEnd φ xs).pos = (d.sinkOut φ 1).trans) : Provable φ ∧ Valid φ := by
  have hc := (d.fol_ant_decides hw3 φ xs).1 h
  exact ⟨d.encCheckFor_provable _ hc, d.encCheckFor_valid _ hc⟩

end FDims

/-! ## Completeness -/

theorem Fits.mono {w w' : ℕ} {dv : List (Formula × Just)} (hf : Fits w dv) (h : w ≤ w') :
    Fits w' dv := by
  have hp : 2 ^ w ≤ 2 ^ w' := Nat.pow_le_pow_right (by norm_num) h
  exact ⟨hf.table.trans hp, hf.claims.trans hp, hf.lines.trans hp,
    fun r xs hr => lt_of_lt_of_le (hf.rels r xs hr) hp,
    fun v vs hv => lt_of_lt_of_le (hf.vars v vs hv) hp,
    fun c hc => ⟨lt_of_lt_of_le (hf.depth c hc).1 hp, lt_of_lt_of_le (hf.depth c hc).2 hp⟩⟩

/-- The bits of the encoding of a derivation, as an input. -/
def derivInput (w : ℕ) (dv : List (Formula × Just)) : List Bool :=
  nodeBits w dv ++ claimBits w dv ++ lineBits w dv

/-- **Completeness, for the ant**: every provable `φ` has a layout of width at least 3 and an
input, the encoding of a derivation of `φ`, on which the ant ends on the head of sink 1. -/
theorem fol_ant_complete {φ : Formula} (h : Provable φ) :
    ∃ (d : FDims) (_ : 3 ≤ d.w) (xs : List Bool), (d.antEnd φ xs).pos = (d.sinkOut φ 1).trans := by
  obtain ⟨dv, hd, hl⟩ := provable_iff_deriv.1 h
  obtain ⟨hne, hlast⟩ := last_of_getLast? hl
  have hf : Fits (fitW dv + 3) dv := (fits_fitW dv).mono (by omega)
  refine ⟨fDims (fitW dv + 3) dv, by simp [fDims], derivInput (fitW dv + 3) dv, ?_⟩
  rw [FDims.fol_ant_decides _ (by simp [fDims])]
  exact encCheckFor_complete hf hd hne hlast

/-- **Provable = accepted by an ant**: `φ` is provable exactly when some layout, of width at least
3, has an input on which the ant ends on the head of sink 1. -/
theorem provable_iff_ant {φ : Formula} :
    Provable φ ↔ ∃ (d : FDims) (_ : 3 ≤ d.w) (xs : List Bool),
      (d.antEnd φ xs).pos = (d.sinkOut φ 1).trans := by
  refine ⟨fol_ant_complete, ?_⟩
  rintro ⟨d, hw3, xs, h⟩
  exact (d.fol_ant_sound hw3 φ xs h).1

/-- **What an ant accepts is valid**: true in every structure, under every assignment. -/
theorem valid_of_ant {φ : Formula} {d : FDims} (hw3 : 3 ≤ d.w) {xs : List Bool}
    (h : (d.antEnd φ xs).pos = (d.sinkOut φ 1).trans) : Valid φ :=
  (d.fol_ant_sound hw3 φ xs h).2

/-- Example: the quantifier swap `∀x ∀y R x y → ∀y ∀x R x y` is accepted by an ant. -/
theorem swap_ant : ∃ (d : FDims) (_ : 3 ≤ d.w) (xs : List Bool),
    (d.antEnd (.imp swapL swapR) xs).pos = (d.sinkOut (.imp swapL swapR) 1).trans :=
  fol_ant_complete (provable_iff_deriv.2 ⟨_, swap_checks⟩)

end FOL

end Ant
