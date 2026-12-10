import Lpl.EveryFunction

/-!
# The ant checks resolution proofs

A concrete proof system, handed to `every_function`.

* **Clauses** over `V` variables: a set of positive and a set of negative literals.
* A **resolution step** `(i, j, v)` resolves clause `i` (containing `v`) with clause `j`
  (containing `¬v`) and appends the resolvent. A **refutation** of a formula `F` is a list of
  steps that derives the empty clause.
* `accepts_sound`: **if the checker accepts, `F` is unsatisfiable** (soundness of resolution).
* The example: `F = (x ∨ y) ∧ (x ∨ ¬y) ∧ (¬x ∨ y) ∧ (¬x ∨ ¬y)`, proofs of 3 steps encoded in
  21 bits. `ant_checks_resolution`: on every input, the ant runs south-east exactly when the
  input is a valid refutation, and then `F` really is unsatisfiable (`ant_verdict_sound`). The
  refutation "x, ¬x, ⊥" is accepted (`refutation_accepted`).
-/

namespace Ant

namespace Res

/-- A clause over `V` variables. -/
structure Clause (V : ℕ) where
  pos : Fin V → Bool
  neg : Fin V → Bool

variable {V : ℕ}

/-- An assignment satisfies a clause if it makes one of its literals true. -/
def Clause.Sat (α : Fin V → Bool) (C : Clause V) : Prop :=
  ∃ v, (C.pos v = true ∧ α v = true) ∨ (C.neg v = true ∧ α v = false)

/-- The empty clause. -/
def Clause.empty (C : Clause V) : Bool := decide (∀ v, C.pos v = false ∧ C.neg v = false)

theorem Clause.not_sat_of_empty {C : Clause V} (h : C.empty = true) (α : Fin V → Bool) :
    ¬ C.Sat α := by
  rintro ⟨v, hv | hv⟩
  · have := ((decide_eq_true_iff).1 h v).1; simp_all
  · have := ((decide_eq_true_iff).1 h v).2; simp_all

/-- The resolvent of `C` (containing `v`) and `D` (containing `¬v`):
`(C \ {v}) ∪ (D \ {¬v})`. -/
def resolve (C D : Clause V) (v : Fin V) : Clause V :=
  ⟨fun u => (C.pos u && decide (u ≠ v)) || D.pos u, fun u => C.neg u || (D.neg u && decide (u ≠ v))⟩

/-- **Resolution is sound**: an assignment satisfying both premises satisfies the resolvent. -/
theorem resolve_sound {C D : Clause V} {v : Fin V} {α : Fin V → Bool}
    (hC : C.Sat α) (hD : D.Sat α) : (resolve C D v).Sat α := by
  by_cases hav : α v = true
  · -- `¬v` is false, so `D` is satisfied by a literal other than `¬v`
    obtain ⟨u, hu | hu⟩ := hD
    · exact ⟨u, Or.inl ⟨by simp [resolve, hu.1], hu.2⟩⟩
    · have hne : u ≠ v := fun e => by subst e; simp_all
      exact ⟨u, Or.inr ⟨by simp [resolve, hu.1, hne], hu.2⟩⟩
  · -- `v` is false, so `C` is satisfied by a literal other than `v`
    obtain ⟨u, hu | hu⟩ := hC
    · have hne : u ≠ v := fun e => by subst e; simp_all
      exact ⟨u, Or.inl ⟨by simp [resolve, hu.1, hne], hu.2⟩⟩
    · exact ⟨u, Or.inr ⟨by simp [resolve, hu.1], hu.2⟩⟩

/-- Run the steps from the clause list `cs`, appending resolvents; `none` on an invalid step. -/
def run : List (Clause V) → List (ℕ × ℕ × Fin V) → Option (List (Clause V))
  | cs, [] => some cs
  | cs, (i, j, v) :: rest =>
    match cs[i]?, cs[j]? with
    | some C, some D => if C.pos v && D.neg v then run (cs ++ [resolve C D v]) rest else none
    | _, _ => none

/-- Every clause produced is satisfied by any assignment that satisfies the starting list. -/
theorem run_sound {α : Fin V → Bool} :
    ∀ (cs : List (Clause V)) (steps : List (ℕ × ℕ × Fin V)) (cs' : List (Clause V)),
      run cs steps = some cs' → (∀ C ∈ cs, C.Sat α) → ∀ C ∈ cs', C.Sat α
  | cs, [], cs', h, hs => by
    simp only [run, Option.some.injEq] at h; subst h; exact hs
  | cs, (i, j, v) :: rest, cs', h, hs => by
    simp only [run] at h
    split at h
    · rename_i C D hCi hDj
      split_ifs at h
      refine run_sound _ rest cs' h ?_
      intro E hE
      rcases List.mem_append.1 hE with hE | hE
      · exact hs E hE
      · rw [List.mem_singleton] at hE; subst hE
        exact resolve_sound (hs C (List.mem_of_getElem? hCi)) (hs D (List.mem_of_getElem? hDj))
    · exact absurd h (by simp)

/-- The checker accepts if every step is valid and the empty clause has been derived. -/
def accepts (F : List (Clause V)) (steps : List (ℕ × ℕ × Fin V)) : Bool :=
  match run F steps with
  | some cs => cs.any Clause.empty
  | none => false

/-- **The checker is sound**: if it accepts, no assignment satisfies `F`. -/
theorem accepts_sound {F : List (Clause V)} {steps : List (ℕ × ℕ × Fin V)}
    (h : accepts F steps = true) : ¬ ∃ α : Fin V → Bool, ∀ C ∈ F, C.Sat α := by
  rintro ⟨α, hα⟩
  unfold accepts at h
  split at h
  · rename_i cs hrun
    obtain ⟨C, hC, hemp⟩ := List.any_eq_true.1 h
    exact Clause.not_sat_of_empty hemp α (run_sound F steps cs hrun hα C hC)
  · exact absurd h (by simp)

/-! ## Encoding proofs as bits -/

/-- The number written little-endian in `len` bits starting at `start`. -/
def bitsToNat (b : ℕ → Bool) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => (if b start then 1 else 0) + 2 * bitsToNat b (start + 1) len

/-- Decode `L` steps of `2 * wI + 1` bits each (two indices of `wI` bits and one variable bit,
for two variables). -/
def decode (b : ℕ → Bool) (L wI : ℕ) : List (ℕ × ℕ × Fin 2) :=
  (List.range L).map fun s =>
    (bitsToNat b (s * (2 * wI + 1)) wI, bitsToNat b (s * (2 * wI + 1) + wI) wI,
      if b (s * (2 * wI + 1) + 2 * wI) then 1 else 0)

/-! ## The example -/

/-- `x` is variable 0, `y` is variable 1. -/
def lit (px py nx ny : Bool) : Clause 2 :=
  ⟨fun v => if v = 0 then px else py, fun v => if v = 0 then nx else ny⟩

/-- `F = (x ∨ y) ∧ (x ∨ ¬y) ∧ (¬x ∨ y) ∧ (¬x ∨ ¬y)`. -/
def F : List (Clause 2) :=
  [lit true true false false, lit true false false true, lit false true true false,
    lit false false true true]

/-- The checker for 3-step refutations of `F`, as a function of 21 bits. -/
def checker (bits : Fin 21 → Bool) : Bool :=
  accepts F (decode (fun i => if h : i < 21 then bits ⟨i, h⟩ else false) 3 3)

/-- **If the checker accepts any input, `F` is unsatisfiable.** -/
theorem checker_sound (bits : Fin 21 → Bool) (h : checker bits = true) :
    ¬ ∃ α : Fin 2 → Bool, ∀ C ∈ F, C.Sat α :=
  accepts_sound h

/-- The refutation: resolve clauses 0, 1 on `y` (giving `x`, clause 4); clauses 2, 3 on `y`
(giving `¬x`, clause 5); then clauses 4, 5 on `x` (giving the empty clause). Bits are
little-endian: `i`, `j` in 3 bits each, then the variable. -/
def refutation : Fin 21 → Bool := fun k =>
  ([false, false, false,  true, false, false,  true,     -- step 1: (0, 1, y)
    false, true, false,   true, true, false,   true,     -- step 2: (2, 3, y)
    false, false, true,   true, false, true,   false] : List Bool).getD k.val false  -- (4, 5, x)

theorem refutation_accepted : checker refutation = true := by decide

theorem zero_rejected : checker (fun _ => false) = false := by decide

/-- A near miss: the same proof, but the last step resolves on `y` instead of `x`. -/
def wrongPivot : Fin 21 → Bool := fun k => if k.val = 20 then true else refutation k

theorem wrongPivot_rejected : checker wrongPivot = false := by decide

end Res

/-- **The ant checks resolution refutations of `F`.** For each of the 2²¹ possible 21-bit
inputs, the ant on the compiled layout ends on a highway heading south-east exactly when the
input is a valid refutation. -/
theorem ant_checks_resolution (bits : Fin 21 → Bool) :
    ∃ T, IsHighway (seed.addBlack ((layoutOf 21 Res.checker).black (encodeInput 21 bits))) T 104 ∧
      ((run (T + 104) (seed.addBlack ((layoutOf 21 Res.checker).black (encodeInput 21 bits)))).pos -
        (run T (seed.addBlack ((layoutOf 21 Res.checker).black (encodeInput 21 bits)))).pos =
          shiftSE ↔ Res.checker bits = true) :=
  every_function 21 Res.checker bits

/-- **The ant's verdict is sound**: if the ant runs south-east on any input, the formula `F`
really is unsatisfiable. -/
theorem ant_verdict_sound (bits : Fin 21 → Bool) :
    ∃ T, IsHighway (seed.addBlack ((layoutOf 21 Res.checker).black (encodeInput 21 bits))) T 104 ∧
      ((run (T + 104) (seed.addBlack ((layoutOf 21 Res.checker).black (encodeInput 21 bits)))).pos -
        (run T (seed.addBlack ((layoutOf 21 Res.checker).black (encodeInput 21 bits)))).pos =
          shiftSE → ¬ ∃ α : Fin 2 → Bool, ∀ C ∈ Res.F, C.Sat α) := by
  obtain ⟨T, hH, hiff⟩ := ant_checks_resolution bits
  exact ⟨T, hH, fun h => Res.checker_sound bits (hiff.1 h)⟩

/-- **On the refutation, the ant runs south-east.** -/
theorem ant_accepts_refutation :
    ∃ T, IsHighway (seed.addBlack ((layoutOf 21 Res.checker).black
        (encodeInput 21 Res.refutation))) T 104 ∧
      (run (T + 104) (seed.addBlack ((layoutOf 21 Res.checker).black
          (encodeInput 21 Res.refutation)))).pos -
        (run T (seed.addBlack ((layoutOf 21 Res.checker).black
          (encodeInput 21 Res.refutation)))).pos = shiftSE := by
  obtain ⟨T, hH, hiff⟩ := ant_checks_resolution Res.refutation
  exact ⟨T, hH, hiff.2 Res.refutation_accepted⟩

end Ant
