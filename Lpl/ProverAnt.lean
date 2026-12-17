import Lpl.Final
import Lpl.ProverGoal

/-!
# The ant accepts the prover's proofs

The prover (`Lpl/Prover.lean`, `Lpl/ProverGoal.lean`) returns, for every tautology built from `→`
and `¬`, a derivation that `checkDeriv` accepts. The polynomial ant checker (`Lpl/Final.lean`)
ends on the head of sink 1 exactly on the encodings of such derivations. Together:

* `ant_accepts_proof`: for any derivation the prover returns, there is a width and an input (its
  encoding) on which the ant ends on the head of sink 1;
* `ant_accepts_tautology`: every tautology built from `→` and `¬` gets such a proof and such an
  input;
* `provable_iff_ant`: a formula is provable exactly when some ant layout of width at least 3 ends on
  the head of its sink 1, and for formulas built from `→` and `¬`, exactly when it is a tautology.
-/

namespace Ant

/-- The index of a variable, `0` for anything else. -/
def varIdx : Form → ℕ
  | .var n => n
  | _ => 0

theorem le_sum_of_mem {l : List ℕ} {n : ℕ} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- A width that fits a derivation: big enough for its table, its lines and its variables. -/
def fitW (dv : List (Form × Just)) : ℕ :=
  3 + (derivTable dv).length + dv.length + ((derivTable dv).map varIdx).sum

theorem three_le_fitW (dv : List (Form × Just)) : 3 ≤ fitW dv := by
  unfold fitW; omega

/-- **Every derivation fits a width**: `fitW`. -/
theorem fits_fitW (dv : List (Form × Just)) : Fits (fitW dv) dv where
  table := by
    have := Nat.lt_two_pow_self (n := fitW dv)
    have : (derivTable dv).length ≤ fitW dv := by unfold fitW; omega
    omega
  lines := by
    have := Nat.lt_two_pow_self (n := fitW dv)
    have : dv.length ≤ fitW dv := by unfold fitW; omega
    omega
  vars := by
    intro n hn
    have hs : n ≤ ((derivTable dv).map varIdx).sum :=
      le_sum_of_mem (List.mem_map.2 ⟨_, hn, rfl⟩)
    have := Nat.lt_two_pow_self (n := fitW dv)
    have : n ≤ fitW dv := by unfold fitW; omega
    omega

/-- A derivation whose last formula is `φ`, in the form `ant_complete_pos` takes. -/
theorem last_of_getLast? {dv : List (Form × Just)} {φ : Form}
    (h : (dv.map Prod.fst).getLast? = some φ) :
    ∃ hne : dv ≠ [], (dv.getLast hne).1 = φ := by
  have hne : dv ≠ [] := by
    rintro rfl
    simp at h
  refine ⟨hne, ?_⟩
  rw [List.getLast?_eq_some_getLast (by simpa using hne), List.getLast_map] at h
  exact Option.some.inj h

/-- **The ant accepts every checked derivation**: a derivation of `φ` that `checkDeriv` accepts has
an input, its encoding, on which the ant of width `fitW dv` ends on the head of sink 1. -/
theorem ant_accepts_deriv {dv : List (Form × Just)} {φ : Form} (hd : checkDeriv [] dv = true)
    (hl : (dv.map Prod.fst).getLast? = some φ) :
    ∃ xs : List Bool,
      ((derivDims (fitW dv) dv).antEnd φ xs).pos =
        ((derivDims (fitW dv) dv).sinkOut φ 1).trans := by
  obtain ⟨hne, hlast⟩ := last_of_getLast? hl
  exact ant_complete_pos (three_le_fitW dv) (fits_fitW dv) hd hne hlast

/-- **The ant accepts the prover's proofs**: whatever `proverG` returns for `φ`, the ant of width
`fitW d` ends on the head of sink 1 on its encoding. -/
theorem ant_accepts_proof {φ : Form} {d : List (Form × Just)} (h : proverG φ = some d) :
    ∃ xs : List Bool,
      ((derivDims (fitW d) d).antEnd φ xs).pos = ((derivDims (fitW d) d).sinkOut φ 1).trans :=
  ant_accepts_deriv (proverG_sound h).1 (proverG_sound h).2

/-- **The ant accepts the prover's proof of every tautology** built from `→` and `¬`. -/
theorem ant_accepts_tautology {φ : Form} (hf : φ.ImpNeg) (ht : ∀ x, φ.eval x = true) :
    ∃ d, proverG φ = some d ∧ ∃ xs : List Bool,
      ((derivDims (fitW d) d).antEnd φ xs).pos = ((derivDims (fitW d) d).sinkOut φ 1).trans := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ((proverG_isSome_iff hf).2 (completeness hf ht))
  exact ⟨d, hd, ant_accepts_proof hd⟩

/-- **Provable = accepted by an ant**, for formulas built from `→` and `¬`: `φ` is provable exactly
when some ant layout, of width at least 3, ends on the head of its sink 1 on some input. -/
theorem provable_iff_ant {φ : Form} (hf : φ.ImpNeg) :
    Provable φ ↔ ∃ (D : Dims) (_ : 3 ≤ D.w) (xs : List Bool),
      (D.antEnd φ xs).pos = (D.sinkOut φ 1).trans := by
  constructor
  · intro hp
    obtain ⟨d, hd, xs, hx⟩ := ant_accepts_tautology hf (soundness hp)
    exact ⟨derivDims (fitW d) d, three_le_fitW d, xs, hx⟩
  · rintro ⟨D, hw3, xs, hx⟩
    exact D.ant_sound_pos hw3 φ xs hx

/-- **Tautology = accepted by an ant**, for formulas built from `→` and `¬`. -/
theorem tautology_iff_ant {φ : Form} (hf : φ.ImpNeg) :
    (∀ x, φ.eval x = true) ↔ ∃ (D : Dims) (_ : 3 ≤ D.w) (xs : List Bool),
      (D.antEnd φ xs).pos = (D.sinkOut φ 1).trans :=
  (provable_iff_tautology hf).symm.trans (provable_iff_ant hf)

end Ant
