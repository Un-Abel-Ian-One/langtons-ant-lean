import Lpl.Kalmar

/-!
# Ulrich's u4 is not a single axiom for positive implication

Dolph Ulrich reduced the question "is there a single axiom for positive implication shorter
than Meredith's 17 symbols?" to four formulas of length 15. Fitelson and Peltier (J. Automated
Reasoning 70, article 5, 2026) refuted three of them and left the fourth open:

  u4 = ((x → y) → z) → ((y → (z → u)) → (y → u)).

It is a theorem (`u4_provable`), but from it alone, by substitution and modus ponens, not even
`Q → Q` follows (`not_derivable_id`), so it is not a single axiom (`not_single_axiom`).

The argument is the one of B. Yoo's preprint "An explicit infinite model refuting Ulrich's u4"
(Zenodo 21987699, 18 August 2026), reorganised so that no substitution reasoning is needed:
everything is about the shape and size of concrete formulas.

Write `C a b r = (a → (b → r)) → (a → r)`, so `u4 = ((x → y) → z) → C y z u`. Everything
derivable from u4 is **Good**: an instance of u4, or `C a b r` for a pair `R a b`, where
`R a (C p a c)` (the base) and `R a b → R (b → r) (a → r)` (the step). Condensed detachment from
u4 alone (`tools/condensed.py` with u4 as the only axiom) shows the same chain: exactly one new
most general theorem at every proof size, always u4 applied to the previous one.

* `interlock`: if `R a b`, neither of `a`, `b` is the other one followed by `→ W`.
* `no_major`: no Good formula has the form `a → (b → r)` with `R a b`; so a Good major premise
  of modus ponens is always an instance of u4.
* `Good.mp`, `Good.subst`: Good formulas are closed under modus ponens and substitution.
* `not_good_id`: `Q → Q` is never Good.

The proofs use only that `→` is injective and that a formula is never the same size as a proper
part of it, so they hold over all of `Form` (substitutions may bring in `¬`, `∧`, `∨`).

Standard axioms only.
-/

namespace Ant
namespace Ulrich

local infixr:25 " ⇒ " => Form.imp

/-- The number of symbols of a formula. -/
def sz : Form → ℕ
  | .var _ => 1
  | .neg f => sz f + 1
  | .and f g | .or f g | .imp f g => sz f + sz g + 1

theorem sz_imp (f g : Form) : sz (f ⇒ g) = sz f + sz g + 1 := rfl

/-- Ulrich's u4: `((x → y) → z) → ((y → (z → u)) → (y → u))`, variables 0, 1, 2, 3. -/
def u4 : Form :=
  ((.var 0 ⇒ .var 1) ⇒ .var 2) ⇒ ((.var 1 ⇒ (.var 2 ⇒ .var 3)) ⇒ (.var 1 ⇒ .var 3))

/-- What follows from a single axiom by substitution and modus ponens. -/
inductive Derivable (ax : Form) : Form → Prop
  | inst (σ : ℕ → Form) : Derivable ax (ax.subst σ)
  | subst {f : Form} (σ : ℕ → Form) : Derivable ax f → Derivable ax (f.subst σ)
  | mp {p q : Form} : Derivable ax p → Derivable ax (p ⇒ q) → Derivable ax q

/-- `C a b r = (a → (b → r)) → (a → r)`. -/
def C (a b r : Form) : Form := (a ⇒ (b ⇒ r)) ⇒ (a ⇒ r)

/-- An instance of u4. -/
def U (x y z u : Form) : Form := ((x ⇒ y) ⇒ z) ⇒ C y z u

theorem u4_subst (σ : ℕ → Form) : u4.subst σ = U (σ 0) (σ 1) (σ 2) (σ 3) := rfl

theorem C_subst (a b r : Form) (σ : ℕ → Form) :
    (C a b r).subst σ = C (a.subst σ) (b.subst σ) (r.subst σ) := rfl

theorem U_subst (x y z u : Form) (σ : ℕ → Form) :
    (U x y z u).subst σ = U (x.subst σ) (y.subst σ) (z.subst σ) (u.subst σ) := rfl

/-- The pairs `(a, b)` for which `C a b r` is derivable: the instances of `(A n, B n)` of the
preprint, with `A 2 = a`, `B 2 = C b a c`, `A (n+1) = B n → r n`, `B (n+1) = A n → r n`. -/
inductive R : Form → Form → Prop
  | base (a p c : Form) : R a (C p a c)
  | step {a b : Form} (r : Form) : R a b → R (b ⇒ r) (a ⇒ r)

/-- The countermodel: instances of u4, and `C a b r` with `R a b`. -/
def Good (f : Form) : Prop := (∃ x y z u, f = U x y z u) ∨ ∃ a b r, R a b ∧ f = C a b r

/-- **Interlocking**: if `R a b`, then `a ≠ b → W` and `b ≠ a → W`, whatever `W`. -/
theorem interlock {a b : Form} (h : R a b) : ∀ W, a ≠ (b ⇒ W) ∧ b ≠ (a ⇒ W) := by
  induction h with
  | base a p c =>
    intro W
    constructor
    · intro e
      have := congrArg sz e
      simp only [C, sz_imp] at this; omega
    · intro e
      simp only [C, Form.imp.injEq] at e
      have := congrArg sz e.1
      simp only [sz_imp] at this; omega
  | step r _ ih =>
    intro W
    constructor
    · intro e
      simp only [Form.imp.injEq] at e
      exact (ih r).2 e.1
    · intro e
      simp only [Form.imp.injEq] at e
      exact (ih r).1 e.1

/-- **The major-premise obstruction**: if `R a b`, then `a → (b → r)` is not Good. -/
theorem no_major {a b : Form} (h : R a b) (r : Form) : ¬ Good (a ⇒ (b ⇒ r)) := by
  rintro (⟨x, y, z, u, e⟩ | ⟨a', b', r', h', e⟩)
  · cases h with
    | base a p c =>
      -- `C p a c = y → (z → u)` puts `a` inside `y`, while `a = (x → y) → z`
      simp only [U, C, Form.imp.injEq] at e
      obtain ⟨ea, ⟨ey, -⟩, -⟩ := e
      have h1 := congrArg sz ea
      have h2 := congrArg sz ey
      simp only [sz_imp] at h1 h2
      omega
    | step r0 _ =>
      -- the last step makes `r0 = z` and `r0 = z → u`
      simp only [U, C, Form.imp.injEq] at e
      obtain ⟨⟨-, e1⟩, ⟨-, e2⟩, -⟩ := e
      have := congrArg sz (e2.symm.trans e1)
      simp only [sz_imp] at this
      omega
  · simp only [C, Form.imp.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact (interlock h _).1 rfl

/-- Good formulas are closed under **modus ponens**. -/
theorem Good.mp {X Y : Form} (hX : Good X) (hXY : Good (X ⇒ Y)) : Good Y := by
  rcases hXY with ⟨x, y, z, u, e⟩ | ⟨a, b, r, h, e⟩
  · simp only [U, Form.imp.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases hX with ⟨x', y', z', u', e⟩ | ⟨a, b, r, h, e⟩
    · -- the minor premise is u4 too: the result is `C z' (C y' z' u') u`, a base pair
      simp only [U, Form.imp.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      exact Or.inr ⟨_, _, _, R.base _ _ _, rfl⟩
    · -- the minor premise is `C a b r`: one step along the chain
      simp only [C, Form.imp.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      exact Or.inr ⟨_, _, _, R.step r h, rfl⟩
  · simp only [C, Form.imp.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact absurd hX (no_major h r)

theorem R.subst {a b : Form} (h : R a b) (σ : ℕ → Form) : R (a.subst σ) (b.subst σ) := by
  induction h with
  | base a p c => exact R.base _ _ _
  | step r _ ih => exact R.step (r.subst σ) ih

/-- Good formulas are closed under **substitution**. -/
theorem Good.subst {f : Form} (h : Good f) (σ : ℕ → Form) : Good (f.subst σ) := by
  rcases h with ⟨x, y, z, u, rfl⟩ | ⟨a, b, r, h, rfl⟩
  · exact Or.inl ⟨_, _, _, _, U_subst x y z u σ⟩
  · exact Or.inr ⟨_, _, _, h.subst σ, C_subst a b r σ⟩

/-- Everything derivable from u4 is Good. -/
theorem Derivable.good {f : Form} (h : Derivable u4 f) : Good f := by
  induction h with
  | inst σ => exact Or.inl ⟨_, _, _, _, u4_subst σ⟩
  | subst σ _ ih => exact ih.subst σ
  | mp _ _ ih1 ih2 => exact ih1.mp ih2

/-- **No `Q → Q` is Good.** -/
theorem not_good_id (Q : Form) : ¬ Good (Q ⇒ Q) := by
  rintro (⟨x, y, z, u, e⟩ | ⟨a, b, r, _, e⟩)
  · -- `(x → y) → z = (y → (z → u)) → (y → u)` makes `y` bigger than `z` and `z` bigger than `y`
    simp only [U, C, Form.imp.injEq] at e
    have e3 := e.1.symm.trans e.2
    simp only [Form.imp.injEq] at e3
    obtain ⟨⟨-, e1⟩, e2⟩ := e3
    have h1 := congrArg sz e1
    have h2 := congrArg sz e2
    simp only [sz_imp] at h1 h2
    omega
  · simp only [C, Form.imp.injEq] at e
    have e3 := e.1.symm.trans e.2
    simp only [Form.imp.injEq] at e3
    have := congrArg sz e3.2
    simp only [sz_imp] at this
    omega

/-- **From u4 alone, `Q → Q` does not follow**, for any formula `Q`. -/
theorem not_derivable_id (Q : Form) : ¬ Derivable u4 (Q ⇒ Q) :=
  fun h => not_good_id Q h.good

/-- u4 is a theorem: a tautology built from `→`, so provable by completeness. -/
theorem u4_provable : Provable u4 :=
  completeness (by simp [u4, Form.ImpNeg]) (by
    intro x
    simp only [u4, Form.eval]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl)

/-- **Ulrich's u4 is not a single axiom**: it is a theorem, and so is `A → A`, but `A → A`
does not follow from u4 by substitution and modus ponens. -/
theorem not_single_axiom :
    Provable u4 ∧ Provable (fA ⇒ fA) ∧ ¬ Derivable u4 (fA ⇒ fA) :=
  ⟨u4_provable, provable_A_imp_A, not_derivable_id fA⟩

end Ulrich
end Ant
