import Lpl.FOLTaut
import Mathlib.Tactic.DeriveEncodable

/-!
# The completeness theorem: every valid first-order formula is provable

**`completeness`**: `Valid φ → Provable φ`, and with soundness **`provable_iff_valid`**. The
proof is Henkin's, with de Bruijn variables standing in for the new constants.

* **Consistent sets.** `Thm Γ φ`: some finite list of members of `Γ` proves `φ` as hypotheses
  (`l →* φ` is provable). `Cons Γ`: no `φ` with both `φ` and `¬φ`. Since every tautology is provable
  (`Lpl/FOLTaut.lean`), the propositional facts about them are one-line checks.
* **The Henkin set** (`Delta φ`), for an unprovable `φ`: start from `[¬φ]` and go through all
  formulas (`enum`, from `Encodable`); add each one if that stays consistent, and otherwise its
  negation, and, for `¬∀ψ`, a witness `¬ψ[c]` with `c` above every free variable so far. Every stage
  is a finite list, so such a `c` exists; it is fresh, so the witness keeps the set consistent
  (`cons_witness`, by generalization on a fresh variable). The union is consistent, complete
  (`ψ` or `¬ψ` is in it), closed under `Thm`, and has witnesses (`Delta_henkin`).
* **The term model.** Domain `ℕ`, the variables themselves; `R x₁ … xₖ` holds when the atom is in
  the set. **`truth`**: under the identity assignment, a formula holds exactly when it is in the
  set (by induction on size; for `∀ψ`, the instances `ψ[a]` have the size of `ψ`). The set
  contains `¬φ`, so `φ` fails in the term model: it is not valid.

Standard axioms only.
-/

namespace Ant
namespace FOL

deriving instance Encodable for Formula

/-! ## Consistent sets -/

/-- `Γ` proves `φ`: some list of members of `Γ`, as hypotheses, proves `φ`. -/
def Thm (Γ : Formula → Prop) (φ : Formula) : Prop :=
  ∃ l : List Formula, (∀ h ∈ l, Γ h) ∧ Provable (chain l φ)

/-- `Γ` is consistent. -/
def Cons (Γ : Formula → Prop) : Prop := ∀ φ, ¬ (Thm Γ φ ∧ Thm Γ (.neg φ))

/-- `Γ` with `a` added. -/
def Ins (a : Formula) (Γ : Formula → Prop) : Formula → Prop := fun x => x = a ∨ Γ x

theorem thm_mono {Γ Δ : Formula → Prop} (hs : ∀ x, Γ x → Δ x) {φ : Formula} (h : Thm Γ φ) :
    Thm Δ φ := by
  obtain ⟨l, hl, hp⟩ := h
  exact ⟨l, fun x hx => hs x (hl x hx), hp⟩

theorem cons_mono {Γ Δ : Formula → Prop} (hs : ∀ x, Γ x → Δ x) (h : Cons Δ) : Cons Γ :=
  fun φ ⟨h1, h2⟩ => h φ ⟨thm_mono hs h1, thm_mono hs h2⟩

theorem thm_of_provable {Γ : Formula → Prop} {φ : Formula} (h : Provable φ) : Thm Γ φ :=
  ⟨[], by simp, h⟩

theorem thm_of_mem {Γ : Formula → Prop} {φ : Formula} (h : Γ φ) : Thm Γ φ :=
  ⟨[φ], by simp [h], taut_provable fun x => by simp [chain, evalP]⟩

theorem thm_mp {Γ : Formula → Prop} {φ ψ : Formula} (h1 : Thm Γ φ) (h2 : Thm Γ (.imp φ ψ)) :
    Thm Γ ψ := by
  obtain ⟨l1, hl1, hp1⟩ := h1
  obtain ⟨l2, hl2, hp2⟩ := h2
  refine ⟨l1 ++ l2, fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact hl1 x hx
    · exact hl2 x hx
  · have t : Provable (.imp (chain l1 φ) (.imp (chain l2 (.imp φ ψ)) (chain (l1 ++ l2) ψ))) :=
      taut_provable fun x => by
        simp only [evalP, evalP_chain, List.all_append]
        cases l1.all (evalP x) <;> cases l2.all (evalP x) <;> cases evalP x φ <;>
          cases evalP x ψ <;> rfl
    exact Provable.mp hp2 (Provable.mp hp1 t)

/-- If `Γ` with `a` is inconsistent, `Γ` proves `¬a`. -/
theorem thm_neg_of_incons {Γ : Formula → Prop} {a : Formula} (h : ¬ Cons (Ins a Γ)) :
    Thm Γ (.neg a) := by
  classical
  simp only [Cons, not_forall, not_not] at h
  obtain ⟨φ, ⟨l1, hl1, hp1⟩, ⟨l2, hl2, hp2⟩⟩ := h
  let l := (l1 ++ l2).filter (· ≠ a)
  have hsub : ∀ x ∈ l1 ++ l2, x = a ∨ x ∈ l := fun x hx => by
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr (List.mem_filter.2 ⟨hx, by simpa using hxa⟩)
  refine ⟨l, fun x hx => ?_, ?_⟩
  · obtain ⟨hx, hxa⟩ := List.mem_filter.1 hx
    simp only [ne_eq, decide_eq_true_eq] at hxa
    rcases List.mem_append.1 hx with hx | hx
    · exact (hl1 x hx).resolve_left hxa
    · exact (hl2 x hx).resolve_left hxa
  · have t : Provable (.imp (chain l1 φ) (.imp (chain l2 (.neg φ)) (chain l (.neg a)))) :=
      taut_provable fun x => by
        simp only [evalP, evalP_chain]
        by_cases hL : l.all (evalP x) = true
        · by_cases ha : evalP x a = true
          · have hall : ∀ y ∈ l1 ++ l2, evalP x y = true := fun y hy => by
              rcases hsub y hy with rfl | hy
              · exact ha
              · exact List.all_eq_true.1 hL y hy
            have h1 : l1.all (evalP x) = true :=
              List.all_eq_true.2 fun y hy => hall y (List.mem_append_left _ hy)
            have h2 : l2.all (evalP x) = true :=
              List.all_eq_true.2 fun y hy => hall y (List.mem_append_right _ hy)
            simp only [h1, h2, hL, ha]
            cases evalP x φ <;> rfl
          · simp only [Bool.not_eq_true] at ha
            simp [ha]
        · simp only [Bool.not_eq_true] at hL
          simp [hL]
    exact Provable.mp hp2 (Provable.mp hp1 t)

/-- If `Γ` with `¬b` is inconsistent, `Γ` proves `b`. -/
theorem thm_of_incons_neg {Γ : Formula → Prop} {b : Formula} (h : ¬ Cons (Ins (.neg b) Γ)) :
    Thm Γ b :=
  thm_mp (thm_neg_of_incons h)
    (thm_of_provable (taut_provable fun x => by simp only [evalP]; cases evalP x b <;> rfl))

/-- **A consistent set stays consistent with `a` or with `¬a`.** -/
theorem cons_extend {Γ : Formula → Prop} (h : Cons Γ) (a : Formula) :
    Cons (Ins a Γ) ∨ Cons (Ins (.neg a) Γ) := by
  by_contra hc
  simp only [not_or] at hc
  exact h (.neg a) ⟨thm_neg_of_incons hc.1, thm_neg_of_incons hc.2⟩

/-- **A fresh witness keeps a set consistent**: if `L` with `¬∀ψ` is consistent and `c` is not free
in `L` or in `∀ ψ`, then adding `¬ψ[c]` keeps it consistent. -/
theorem cons_witness {L : List Formula} {ψ : Formula} {c : ℕ} (hL : ∀ h ∈ L, h.fb ≤ c)
    (hψ : (Formula.all ψ).fb ≤ c) (h : Cons (Ins (.neg (.all ψ)) (· ∈ L))) :
    Cons (Ins (.neg (ψ.rename (inst c))) (Ins (.neg (.all ψ)) (· ∈ L))) := by
  by_contra hc
  obtain ⟨l, hl, hp⟩ := thm_of_incons_neg hc
  have hfb : ∀ g ∈ l, g.fb ≤ c := fun g hg => by
    rcases hl g hg with rfl | hg
    · simpa [Formula.fb] using hψ
    · exact hL g hg
  exact h (.all ψ) ⟨⟨l, hl, gen_fresh hfb hψ hp⟩, thm_of_mem (Or.inl rfl)⟩

/-! ## The Henkin set -/

/-- All formulas, in a row. -/
def enum (n : ℕ) : Formula := ((Encodable.decode n : Option Formula)).getD (.atom 0 [])

theorem enum_encode (φ : Formula) : enum (Encodable.encode φ) = φ := by
  simp [enum, Encodable.encodek]

/-- A bound on the free variables of a list of formulas. -/
def maxfb (L : List Formula) : ℕ := (L.map Formula.fb).foldr max 0

theorem le_maxfb {L : List Formula} {h : Formula} (hh : h ∈ L) : h.fb ≤ maxfb L := by
  induction L with
  | nil => simp at hh
  | cons g L ih =>
    simp only [maxfb, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hh with rfl | hh
    · omega
    · have := ih hh; omega

open Classical in
/-- One stage: add `f` if that stays consistent; otherwise `¬f`, with a witness for `¬∀ψ`. -/
noncomputable def step (L : List Formula) (f : Formula) : List Formula :=
  if Cons (Ins f (· ∈ L)) then f :: L
  else match f with
    | .all ψ => .neg (ψ.rename (inst (maxfb (f :: L)))) :: .neg f :: L
    | _ => .neg f :: L

/-- The stages, from `[¬φ]`. -/
noncomputable def stage (φ : Formula) : ℕ → List Formula
  | 0 => [.neg φ]
  | n + 1 => step (stage φ n) (enum n)

/-- **The Henkin set** of `φ`. -/
def Delta (φ : Formula) (ψ : Formula) : Prop := ∃ n, ψ ∈ stage φ n

theorem cons_congr {Γ Δ : Formula → Prop} (he : ∀ x, Γ x ↔ Δ x) (h : Cons Δ) : Cons Γ :=
  cons_mono (fun x hx => (he x).1 hx) h

theorem mem_step {L : List Formula} {f x : Formula} (h : x ∈ L) : x ∈ step L f := by
  unfold step
  split_ifs
  · exact List.mem_cons_of_mem _ h
  · split <;> simp [h]

theorem step_cons {L : List Formula} (h : Cons (· ∈ L)) (f : Formula) : Cons (· ∈ step L f) := by
  unfold step
  split_ifs with hf
  · exact cons_congr (fun x => by simp [Ins]) hf
  · have hn := (cons_extend h f).resolve_left hf
    split
    · rename_i ψ
      have hw := cons_witness (L := L) (ψ := ψ) (c := maxfb (.all ψ :: L))
        (fun g hg => le_maxfb (List.mem_cons_of_mem _ hg)) (le_maxfb List.mem_cons_self) hn
      exact cons_congr (fun x => by simp [Ins]) hw
    · exact cons_congr (fun x => by simp [Ins]) hn

theorem stage_mono (φ : Formula) {m n : ℕ} (h : m ≤ n) {x : Formula} (hx : x ∈ stage φ m) :
    x ∈ stage φ n := by
  induction h with
  | refl => exact hx
  | step _ ih => exact mem_step ih

theorem stage_cons {φ : Formula} (hφ : ¬ Provable φ) : ∀ n, Cons (· ∈ stage φ n)
  | 0 => by
    have h0 : Cons (Ins (.neg φ) (fun _ => False)) := by
      by_contra hc
      obtain ⟨l, hl, hp⟩ := thm_of_incons_neg hc
      have : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => hl x hx
      subst this
      exact hφ hp
    exact cons_congr (fun x => by simp [stage, Ins]) h0
  | n + 1 => step_cons (stage_cons hφ n) _

/-- A finite list of members of the Henkin set lies in one stage. -/
theorem in_stage {φ : Formula} : ∀ l : List Formula, (∀ h ∈ l, Delta φ h) →
    ∃ N, ∀ h ∈ l, h ∈ stage φ N
  | [], _ => ⟨0, by simp⟩
  | h :: l, hl => by
    obtain ⟨n, hn⟩ := hl h List.mem_cons_self
    obtain ⟨N, hN⟩ := in_stage l fun g hg => hl g (List.mem_cons_of_mem _ hg)
    refine ⟨max n N, fun g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact stage_mono φ (le_max_left _ _) hn
    · exact stage_mono φ (le_max_right _ _) (hN g hg)

theorem Delta_thm {φ ψ : Formula} (h : Thm (Delta φ) ψ) : ∃ N, Thm (· ∈ stage φ N) ψ := by
  obtain ⟨l, hl, hp⟩ := h
  obtain ⟨N, hN⟩ := in_stage l hl
  exact ⟨N, l, hN, hp⟩

/-- **The Henkin set is consistent.** -/
theorem Delta_cons {φ : Formula} (hφ : ¬ Provable φ) : Cons (Delta φ) := by
  intro ψ ⟨h1, h2⟩
  obtain ⟨N1, h1⟩ := Delta_thm h1
  obtain ⟨N2, h2⟩ := Delta_thm h2
  exact stage_cons hφ (max N1 N2) ψ
    ⟨thm_mono (fun x hx => stage_mono φ (le_max_left _ _) hx) h1,
     thm_mono (fun x hx => stage_mono φ (le_max_right _ _) hx) h2⟩

/-- At the stage of `ψ`, `ψ` or `¬ψ` goes in. -/
theorem step_self (L : List Formula) (f : Formula) : f ∈ step L f ∨ .neg f ∈ step L f := by
  unfold step
  split_ifs
  · exact Or.inl List.mem_cons_self
  · right; split <;> simp

/-- **The Henkin set is complete.** -/
theorem Delta_complete (φ ψ : Formula) : Delta φ ψ ∨ Delta φ (.neg ψ) := by
  have hs : stage φ (Encodable.encode ψ + 1) = step (stage φ (Encodable.encode ψ)) ψ := by
    simp only [stage, enum_encode]
  have := step_self (stage φ (Encodable.encode ψ)) ψ
  rw [← hs] at this
  rcases this with h | h
  · exact Or.inl ⟨_, h⟩
  · exact Or.inr ⟨_, h⟩

/-- **The Henkin set is closed under proofs.** -/
theorem Delta_closed {φ ψ : Formula} (hφ : ¬ Provable φ) (h : Thm (Delta φ) ψ) : Delta φ ψ :=
  (Delta_complete φ ψ).resolve_right fun hn => Delta_cons hφ ψ ⟨h, thm_of_mem hn⟩

/-- **The Henkin set has witnesses.** -/
theorem Delta_henkin {φ ψ : Formula} (hφ : ¬ Provable φ) (h : Delta φ (.neg (.all ψ))) :
    ∃ c, Delta φ (.neg (ψ.rename (inst c))) := by
  set n := Encodable.encode (Formula.all ψ)
  have hs : stage φ (n + 1) = step (stage φ n) (.all ψ) := by
    simp only [stage, n, enum_encode]
  by_cases hc : Cons (Ins (.all ψ) (· ∈ stage φ n))
  · have hin : Formula.all ψ ∈ stage φ (n + 1) := by
      rw [hs]; unfold step; simp [hc]
    exact absurd ⟨thm_of_mem ⟨_, hin⟩, thm_of_mem h⟩ (Delta_cons hφ _)
  · refine ⟨maxfb (.all ψ :: stage φ n), n + 1, ?_⟩
    rw [hs]; unfold step; simp [hc]

/-! ## The term model -/

/-- The term model of the Henkin set: the variables, with the atoms in the set. -/
abbrev termModel (φ : Formula) : Str := ⟨ℕ, fun r xs => Delta φ (.atom r xs)⟩

/-- A formula's size. -/
def Formula.sz : Formula → ℕ
  | .atom _ _ => 1
  | .neg φ => φ.sz + 1
  | .imp φ ψ => φ.sz + ψ.sz + 1
  | .all φ => φ.sz + 1

theorem sz_rename : ∀ (φ : Formula) (ρ : ℕ → ℕ), (φ.rename ρ).sz = φ.sz
  | .atom _ _, _ => rfl
  | .neg φ, ρ => by simp [Formula.rename, Formula.sz, sz_rename φ]
  | .imp φ ψ, ρ => by simp [Formula.rename, Formula.sz, sz_rename φ, sz_rename ψ]
  | .all φ, ρ => by simp [Formula.rename, Formula.sz, sz_rename φ]

/-- **The truth lemma**: in the term model, under the identity assignment, a formula holds exactly
when it is in the Henkin set. -/
theorem truth {φ : Formula} (hφ : ¬ Provable φ) :
    ∀ n, ∀ ψ : Formula, ψ.sz ≤ n → (Realize (termModel φ) id ψ ↔ Delta φ ψ) := by
  intro n
  induction n with
  | zero => intro ψ h; cases ψ <;> simp [Formula.sz] at h
  | succ n ih =>
    intro ψ hsz
    cases ψ with
    | atom r xs => simp [Realize, termModel]
    | neg ψ =>
      simp only [Formula.sz] at hsz
      simp only [Realize]
      rw [ih ψ (by omega)]
      constructor
      · exact (Delta_complete φ ψ).resolve_left
      · exact fun hn hp => Delta_cons hφ ψ ⟨thm_of_mem hp, thm_of_mem hn⟩
    | imp ψ χ =>
      simp only [Formula.sz] at hsz
      simp only [Realize]
      rw [ih ψ (by omega), ih χ (by omega)]
      constructor
      · intro h
        rcases Delta_complete φ ψ with hp | hn
        · exact Delta_closed hφ (thm_mp (thm_of_mem (h hp))
            (thm_of_provable (taut_provable fun x => by
              simp only [evalP]; cases evalP x ψ <;> cases evalP x χ <;> rfl)))
        · exact Delta_closed hφ (thm_mp (thm_of_mem hn)
            (thm_of_provable (taut_provable fun x => by
              simp only [evalP]; cases evalP x ψ <;> cases evalP x χ <;> rfl)))
      · intro h hp
        exact Delta_closed hφ (thm_mp (thm_of_mem hp) (thm_of_mem h))
    | all ψ =>
      simp only [Formula.sz] at hsz
      have hinst : ∀ a : (termModel φ).α,
          (Realize (termModel φ) (scons a (id : ℕ → (termModel φ).α)) ψ ↔
            Delta φ (ψ.rename (inst a))) := fun a => by
        rw [← ih _ (by rw [sz_rename]; omega), realize_rename]
        have : ((id : ℕ → (termModel φ).α) ∘ inst a) = scons a id := by
          funext i; cases i <;> rfl
        rw [this]
      simp only [Realize]
      simp only [hinst]
      constructor
      · intro h
        rcases Delta_complete φ (.all ψ) with hp | hn
        · exact hp
        · obtain ⟨c, hc⟩ := Delta_henkin hφ hn
          exact absurd ⟨thm_of_mem (h c), thm_of_mem hc⟩ (Delta_cons hφ _)
      · intro h a
        exact Delta_closed hφ (thm_mp (thm_of_mem h) (thm_of_provable (Provable.allE ψ a)))

/-! ## The theorem -/

/-- **The completeness theorem**: every valid formula is provable. -/
theorem completeness {φ : Formula} (h : Valid φ) : Provable φ := by
  by_contra hφ
  have hn : Delta φ (.neg φ) := ⟨0, by simp [stage]⟩
  have := (truth hφ _ (.neg φ) le_rfl).2 hn
  exact this (h (termModel φ) id)

/-- **Provable = valid.** -/
theorem provable_iff_valid {φ : Formula} : Provable φ ↔ Valid φ :=
  ⟨soundness, completeness⟩

end FOL
end Ant
