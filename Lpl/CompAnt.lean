import Lpl.CompInt
import Lpl.Certificate
import Mathlib.Data.Fintype.Prod

/-!
# The ant is a computable process

Mathlib cannot encode a `Finset`, so for computability we use a **list version** of the
ant: `LState = position × heading × list of black cells`. We prove:

* `toState_lstep` / `toState_lrun`: the list version behaves exactly like the real ant;
* `prim_lstep` / `prim_lrun`: one step, and `n` steps, are primitive recursive.

Headings (ℤ/4) and colours (𝔽₂) are finite, so every function *of* them, such as
`turn`, `delta` or addition of headings, is primitive recursive for free (`dom_finite`).
Positions use the integer arithmetic from `CompInt`.
-/

namespace Ant

open Primrec Ant.Comp

instance : Primcodable Heading := inferInstanceAs (Primcodable (Fin 4))
instance : Primcodable Color := inferInstanceAs (Primcodable (Fin 2))

/-! ## The list version of the ant -/

/-- A state with the black cells stored as a list. -/
abbrev LState := Pos × Heading × List Pos

/-- The real state a list state stands for. -/
def LState.toState (l : LState) : State := ⟨l.1, l.2.1, l.2.2.toFinset⟩

def lcolor (b : List Pos) (p : Pos) : Color := if p ∈ b then 1 else 0

/-- Remove `p` from a list. -/
def lerase (p : Pos) (b : List Pos) : List Pos := b.flatMap fun q => if q = p then [] else [q]

theorem mem_lerase {p q : Pos} {b : List Pos} : q ∈ lerase p b ↔ q ∈ b ∧ q ≠ p := by
  simp only [lerase, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hq⟩
    split_ifs at hq with h
    · simp at hq
    · simp only [List.mem_singleton] at hq; subst hq; exact ⟨ha, h⟩
  · rintro ⟨hq, hne⟩
    exact ⟨q, hq, by simp [hne]⟩

/-- One step of the list version: the same rule as `step`. -/
def lstep (l : LState) : LState :=
  let c := lcolor l.2.2 l.1
  let h := l.2.1 + turn c
  (l.1 + delta h, h, if c = 0 then l.1 :: l.2.2 else lerase l.1 l.2.2)

def lrun (n : ℕ) (l : LState) : LState := lstep^[n] l

/-- **The list version steps exactly like the real ant.** -/
theorem toState_lstep (l : LState) : (lstep l).toState = step l.toState := by
  rcases l with ⟨p, h, b⟩
  by_cases hp : p ∈ b
  · simp only [lstep, step, LState.toState, State.color, lcolor, List.mem_toFinset, hp,
      ite_true, one_ne_zero₂, ite_false, State.mk.injEq, true_and]
    ext q; simp [mem_lerase, and_comm]
  · simp [lstep, step, LState.toState, State.color, lcolor, hp]

theorem toState_lrun (n : ℕ) (l : LState) : (lrun n l).toState = run n l.toState := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [lrun, Function.iterate_succ_apply, ← lrun, ih, toState_lstep]
    rfl

/-! ## Primitive recursiveness -/

theorem prim_turn : Primrec turn := dom_finite _
theorem prim_delta : Primrec delta := dom_finite _
theorem prim_headAdd : Primrec₂ ((· + ·) : Heading → Heading → Heading) :=
  (dom_finite fun p : Heading × Heading => p.1 + p.2).to₂

theorem prim_posAdd : Primrec₂ ((· + ·) : Pos → Pos → Pos) :=
  (pair (int_add.comp (fst.comp fst) (fst.comp snd))
    (int_add.comp (snd.comp fst) (snd.comp snd))).of_eq fun _ => rfl

theorem prim_posSub : Primrec₂ ((· - ·) : Pos → Pos → Pos) :=
  (pair (int_sub.comp (fst.comp fst) (fst.comp snd))
    (int_sub.comp (snd.comp fst) (snd.comp snd))).of_eq fun _ => rfl

theorem prim_dot : Primrec₂ dot :=
  (int_add.comp (int_mul.comp (fst.comp fst) (fst.comp snd))
    (int_mul.comp (snd.comp fst) (snd.comp snd))).of_eq fun _ => rfl

theorem prim_posEq : Primrec₂ (fun p q : Pos => decide (p = q)) := Primrec.eq.decide

/-- List membership is primitive recursive. -/
theorem prim_mem : Primrec₂ (fun (p : Pos) (b : List Pos) => decide (p ∈ b)) :=
  (list_any snd (prim_posEq.comp snd (fst.comp fst)).to₂).of_eq fun x => by
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    simp

theorem prim_lcolor : Primrec₂ lcolor :=
  (Primrec.cond (prim_mem.comp snd fst) (const 1) (const 0)).of_eq fun x => by
    simp only [lcolor]; split_ifs with h <;> simp [h]

theorem prim_lerase : Primrec₂ lerase :=
  (list_flatMap snd (Primrec.cond (prim_posEq.comp snd (fst.comp fst)) (const [])
    (list_cons.comp snd (const []))).to₂).of_eq fun x => by
    simp only [lerase]
    congr 1; funext q
    by_cases h : q = x.1 <;> simp [h]

theorem prim_lstep : Primrec lstep := by
  have hc : Primrec fun l : LState => lcolor l.2.2 l.1 := prim_lcolor.comp (snd.comp snd) fst
  have hh : Primrec fun l : LState => l.2.1 + turn (lcolor l.2.2 l.1) :=
    prim_headAdd.comp (fst.comp snd) (prim_turn.comp hc)
  have hz : Primrec fun c : Color => decide (c = 0) := dom_finite _
  exact (pair (prim_posAdd.comp fst (prim_delta.comp hh))
    (pair hh (Primrec.cond (hz.comp hc) (list_cons.comp fst (snd.comp snd))
      (prim_lerase.comp fst (snd.comp snd))))).of_eq fun l => by
    simp only [lstep]
    by_cases h : lcolor l.2.2 l.1 = 0 <;> simp [h]

/-- Running the ant for `n` steps is primitive recursive. -/
theorem prim_lrun : Primrec₂ lrun :=
  (nat_iterate fst snd (prim_lstep.comp snd).to₂).of_eq fun _ => rfl

end Ant
