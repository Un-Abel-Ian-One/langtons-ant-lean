import Lpl.HypDeriv

/-!
# The deduction theorem as a program

`deduction` (`Lpl/Deduction.lean`) says that if `Q` can be derived from `P` and `Γ`, then
`P → Q` can be derived from `Γ`. Here the classic proof becomes a program on derivations:
**`deduce P d`** turns a derivation `d` from the assumptions `P :: Γ` into one from `Γ`, in which
each line `f` of `d` has become `P → f`.

Each line of `d` becomes a block of exactly five lines, the last of them `P → f`, so line `k` of
`d` ends up at line `5k + 4` (padding lines are instances of K):

* an axiom instance, or an assumption other than `P`: `f`, then `f → (P → f)` (K), then `P → f`;
* the assumption `P` itself: the classic five-line derivation of `P → P`;
* modus ponens from `p` (line `i`) and `p → f` (line `j`): the instance
  `(P → (p → f)) → ((P → p) → (P → f))` of S and two steps of modus ponens, from lines
  `5j + 4` and `5i + 4`.

* **`deduce_checks`**: if `checkFrom (P :: Γ)` accepts `d`, then `checkFrom Γ` accepts
  `deduce P d`.
* **`deduce_fst`**: line `5k + 4` of `deduce P d` is `P →` line `k` of `d`; so
  (**`deduce_last`**) its last line is `P →` the last line of `d`.
* Example: **`exampleDeduced_checks`**: applied twice to a small derivation from two
  assumptions, it gives a derivation of `(A → B) → (A → (B → A))` from no assumptions, which the
  original checker `checkDeriv` accepts.

Standard axioms only.
-/

namespace Ant

/-! ## The blocks -/

/-- A padding line: `P → (P → P)`, an instance of K. -/
def padLine (P : Form) : Form × HJust := (.imp P (.imp P P), .ax 0 P P P)

/-- `P → f` from a line `f` that is an axiom instance or an assumption, and K. `b` is the
block's first line. -/
def kBlock (P : Form) (b : ℕ) (f : Form) (j : HJust) : List (Form × HJust) :=
  [padLine P, padLine P, (f, j), (.imp f (.imp P f), .ax 0 f P f), (.imp P f, .mp (b + 2) (b + 3))]

/-- The classic derivation of `P → P`. -/
def idBlock (P : Form) (b : ℕ) : List (Form × HJust) :=
  [(.imp (.imp P (.imp (.imp P P) P)) (.imp (.imp P (.imp P P)) (.imp P P)), .ax 1 P (.imp P P) P),
   (.imp P (.imp (.imp P P) P), .ax 0 P (.imp P P) P),
   (.imp (.imp P (.imp P P)) (.imp P P), .mp (b + 1) b),
   (.imp P (.imp P P), .ax 0 P P P),
   (.imp P P, .mp (b + 3) (b + 2))]

/-- `P → f` from `P → p` (line `5i + 4`) and `P → (p → f)` (line `5j + 4`), by S. -/
def mpBlock (P : Form) (b i j : ℕ) (p f : Form) : List (Form × HJust) :=
  [padLine P, padLine P,
   (.imp (.imp P (.imp p f)) (.imp (.imp P p) (.imp P f)), .ax 1 P p f),
   (.imp (.imp P p) (.imp P f), .mp (5 * j + 4) (b + 2)),
   (.imp P f, .mp (5 * i + 4) (b + 3))]

/-- The block for a line `f` with justification `j`, given the earlier lines `prev`. -/
def dedBlock (P : Form) (prev : List Form) (b : ℕ) (f : Form) : HJust → List (Form × HJust)
  | .ax k a c e => kBlock P b f (.ax k a c e)
  | .hyp => if f = P then idBlock P b else kBlock P b f .hyp
  | .mp i j => mpBlock P b i j (prev[i]?.getD f) f

/-- **The deduction program**, given the earlier lines `prev` of the input. -/
def ded (P : Form) : List Form → List (Form × HJust) → List (Form × HJust)
  | _, [] => []
  | prev, (f, j) :: rest => dedBlock P prev (5 * prev.length) f j ++ ded P (prev ++ [f]) rest

/-- **The deduction theorem as a program**: from a derivation from `P :: Γ`, a derivation from
`Γ` whose lines are `P →` the lines of the input. -/
def deduce (P : Form) (d : List (Form × HJust)) : List (Form × HJust) := ded P [] d

/-! ## Each block checks -/

theorem checkFrom_append (Γ : List Form) : ∀ (out : List Form) (b r : List (Form × HJust)),
    checkFrom Γ out (b ++ r) = (checkFrom Γ out b && checkFrom Γ (out ++ b.map Prod.fst) r)
  | out, [], r => by simp [checkFrom]
  | out, (f, j) :: b, r => by
    simp only [List.cons_append, checkFrom, List.map_cons, checkFrom_append Γ (out ++ [f]) b r,
      Bool.and_assoc, List.append_assoc, List.nil_append]

theorem padLine_ok (Γ prev : List Form) (P : Form) :
    hlineOK Γ prev (padLine P).1 (padLine P).2 = true := by
  simp [padLine, hlineOK, schema, axK, fA, fB, Form.subst, sub3]

theorem kBlock_checks {Γ out : List Form} {P f : Form} {j : HJust}
    (hj : ∀ prev, hlineOK Γ prev f j = true) :
    checkFrom Γ out (kBlock P out.length f j) = true := by
  have h1 := padLine_ok Γ out P
  have h2 := padLine_ok Γ (out ++ [(padLine P).1]) P
  simp only [padLine] at h1 h2
  simp [kBlock, checkFrom, h1, h2, hj, padLine, hlineOK.eq_1, hlineOK.eq_3, schema, axK, fA, fB,
    Form.subst, sub3]

theorem idBlock_checks {Γ out : List Form} {P : Form} :
    checkFrom Γ out (idBlock P out.length) = true := by
  simp [idBlock, checkFrom, hlineOK, schema, axK, axS, fA, fB, fC, Form.subst, sub3]

theorem mpBlock_checks {Γ out : List Form} {P p f : Form} {i j : ℕ}
    (hi : out[5 * i + 4]? = some (.imp P p)) (hj : out[5 * j + 4]? = some (.imp P (.imp p f))) :
    checkFrom Γ out (mpBlock P out.length i j p f) = true := by
  have hil : 5 * i + 4 < out.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  have hjl : 5 * j + 4 < out.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
  simp [mpBlock, checkFrom, padLine, hlineOK, schema, axK, axS, fA, fB, fC, Form.subst, sub3,
    List.getElem?_append_left hil, List.getElem?_append_left hjl, hi, hj]

/-- The invariant of the deduction program: line `5i + 4` of the output so far is `P →` line `i`
of the input so far. -/
def DedInv (P : Form) (prev out : List Form) : Prop :=
  out.length = 5 * prev.length ∧ ∀ i < prev.length, out[5 * i + 4]? = (prev[i]?).map (Form.imp P)

theorem dedBlock_checks {Γ prev out : List Form} {P f : Form} {j : HJust}
    (hinv : DedInv P prev out) (hline : hlineOK (P :: Γ) prev f j = true) :
    checkFrom Γ out (dedBlock P prev (5 * prev.length) f j) = true := by
  obtain ⟨hlen, hl⟩ := hinv
  rw [← hlen]
  cases j with
  | ax k a c e =>
    exact kBlock_checks fun _ => by simpa [hlineOK] using hline
  | hyp =>
    simp only [dedBlock]
    split
    · exact idBlock_checks
    · rename_i hfP
      refine kBlock_checks fun _ => ?_
      simp only [hlineOK, decide_eq_true_eq, List.mem_cons] at hline ⊢
      exact hline.resolve_left hfP
  | mp i j =>
    simp only [hlineOK] at hline
    split at hline
    · rename_i p pq hp hpq
      simp only [decide_eq_true_eq] at hline
      subst hline
      have hi : i < prev.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hp; cases hp
      have hj : j < prev.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hpq; cases hpq
      simp only [dedBlock, hp, Option.getD_some]
      exact mpBlock_checks (by rw [hl i hi, hp]; rfl) (by rw [hl j hj, hpq]; rfl)
    · exact absurd hline (by simp)

theorem dedBlock_length (P : Form) (prev : List Form) (b : ℕ) (f : Form) (j : HJust) :
    (dedBlock P prev b f j).length = 5 := by
  cases j <;> simp only [dedBlock] <;> (try split) <;> rfl

theorem dedBlock_last (P : Form) (prev : List Form) (b : ℕ) (f : Form) (j : HJust) :
    ((dedBlock P prev b f j).map Prod.fst)[4]? = some (.imp P f) := by
  cases j with
  | ax k a c e => rfl
  | hyp =>
    simp only [dedBlock]
    split
    · rename_i h; subst h; rfl
    · rfl
  | mp i j => rfl

theorem DedInv.snoc {P : Form} {prev out : List Form} (hinv : DedInv P prev out) (f : Form)
    (j : HJust) :
    DedInv P (prev ++ [f]) (out ++ (dedBlock P prev (5 * prev.length) f j).map Prod.fst) := by
  obtain ⟨hlen, hl⟩ := hinv
  refine ⟨by simp [hlen, dedBlock_length]; omega, fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left hi, hl i hi]
  · rw [List.getElem?_append_right (by omega), hlen, List.getElem?_append_right le_rfl]
    simp only [show 5 * prev.length + 4 - 5 * prev.length = 4 by omega, Nat.sub_self,
      List.getElem?_singleton, dedBlock_last]
    rfl

/-! ## The deduction program is correct -/

/-- **The output checks**, from any state satisfying the invariant. -/
theorem ded_checks (P : Form) (Γ : List Form) : ∀ (prev out : List Form) (d : List (Form × HJust)),
    DedInv P prev out → checkFrom (P :: Γ) prev d = true → checkFrom Γ out (ded P prev d) = true
  | _, _, [], _, _ => rfl
  | prev, out, (f, j) :: rest, hinv, h => by
    simp only [checkFrom, Bool.and_eq_true] at h
    simp only [ded, checkFrom_append, Bool.and_eq_true]
    exact ⟨dedBlock_checks hinv h.1, ded_checks P Γ _ _ rest (hinv.snoc f j) h.2⟩

/-- **The deduction theorem, as a program**: if `checkFrom (P :: Γ)` accepts `d`, then
`checkFrom Γ` accepts `deduce P d`. -/
theorem deduce_checks {Γ : List Form} {P : Form} {d : List (Form × HJust)}
    (h : checkFrom (P :: Γ) [] d = true) : checkFrom Γ [] (deduce P d) = true :=
  ded_checks P Γ [] [] d ⟨rfl, by simp⟩ h

theorem ded_length (P : Form) : ∀ (prev : List Form) (d : List (Form × HJust)),
    (ded P prev d).length = 5 * d.length
  | _, [] => rfl
  | prev, (f, j) :: rest => by
    simp only [ded, List.length_append, dedBlock_length, ded_length P (prev ++ [f]) rest,
      List.length_cons]
    omega

/-- Line `5k + 4` of the output is `P →` line `k` of the input. -/
theorem ded_fst (P : Form) : ∀ (prev : List Form) (d : List (Form × HJust)) (k : ℕ),
    ((ded P prev d).map Prod.fst)[5 * k + 4]? = ((d.map Prod.fst)[k]?).map (Form.imp P)
  | _, [], k => by simp [ded]
  | prev, (f, j) :: rest, 0 => by
    simp only [ded, List.map_append]
    rw [List.getElem?_append_left (by simp [dedBlock_length]), dedBlock_last]
    rfl
  | prev, (f, j) :: rest, k + 1 => by
    simp only [ded, List.map_append, List.map_cons, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by simp [dedBlock_length]; omega)]
    simp only [List.length_map, dedBlock_length,
      show 5 * (k + 1) + 4 - 5 = 5 * k + 4 by omega]
    exact ded_fst P (prev ++ [f]) rest k

theorem deduce_fst (P : Form) (d : List (Form × HJust)) (k : ℕ) :
    ((deduce P d).map Prod.fst)[5 * k + 4]? = ((d.map Prod.fst)[k]?).map (Form.imp P) :=
  ded_fst P [] d k

/-- **The last line of `deduce P d` is `P →` the last line of `d`.** -/
theorem deduce_last {P f : Form} {d : List (Form × HJust)}
    (h : (d.map Prod.fst).getLast? = some f) :
    ((deduce P d).map Prod.fst).getLast? = some (.imp P f) := by
  have hn : d.length ≠ 0 := by
    intro h0; rw [List.length_eq_zero_iff.1 h0] at h; cases h
  rw [List.getLast?_eq_getElem?] at h ⊢
  simp only [List.length_map, deduce, ded_length] at h ⊢
  have := deduce_fst P d (d.length - 1)
  rw [h] at this
  rw [show 5 * d.length - 1 = 5 * (d.length - 1) + 4 by omega]
  exact this

/-! ## Example: deduction, twice -/

/-- `exampleFrom` (`B → A` from `A` and `A → B`), with both assumptions discharged:
a derivation of `(A → B) → (A → (B → A))` from no assumptions. -/
def exampleDeduced : List (Form × HJust) := deduce (.imp fA fB) (deduce fA exampleFrom)

theorem exampleDeduced_checks :
    checkFrom [] [] exampleDeduced = true ∧
    (exampleDeduced.map Prod.fst).getLast? = some (.imp (.imp fA fB) (.imp fA (.imp fB fA))) ∧
    checkDeriv [] (exampleDeduced.map fun l => (l.1, l.2.toJust)) = true := by
  refine ⟨deduce_checks (deduce_checks exampleFrom_checks),
    deduce_last (deduce_last (by decide)), ?_⟩
  exact checkDeriv_of_checkFrom_nil [] _ (deduce_checks (deduce_checks exampleFrom_checks))

end Ant
