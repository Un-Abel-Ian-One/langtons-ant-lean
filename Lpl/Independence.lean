import Lpl.Hilbert

/-!
# Independence of the axioms: none of K, S, CP can be dropped

`ProvableWithout k f`: `f` can be proved from instances of the two schemas other than `k`, by
modus ponens. Each schema is **independent** of the other two: it is not provable without
itself (`K_independent`, `S_independent`, `CP_independent`).

The method (E. Mendelson, *Introduction to Mathematical Logic*, §1.4) replaces truth tables by
other tables. A `TruthTable` has a set of values, a table for `→` and one for `¬`, and some
values marked **designated** (the analogue of "true"). If the two other axioms are designated
under every assignment and modus ponens keeps designated values designated, then everything
provable without the third axiom is designated (`TruthTable.designated`). So a table under which
the third axiom takes an undesignated value proves it independent.

* **CP**: ordinary truth values, but `¬x` is always false. K and S do not mention `¬`, and CP
  becomes `A → B`, false when `A` is true and `B` is false (`tableCP`).
* **K** and **S**: three values `0, 1, 2` with `0` designated (`tableK`, `tableS`).
* **`two_values_not_enough_K`**, **`two_values_not_enough_S`**: no table with two values can
  show K or S independent, so three values are the fewest possible.

`∧` and `∨` are read through their translations, `A ∧ B` as `¬(A → ¬B)` and `A ∨ B` as `¬A → B`;
the axioms do not use them.

Standard axioms only.
-/

namespace Ant

/-! ## Tables -/

/-- A **truth table** over the values `V`: tables for `→` and `¬`, and the designated values. -/
structure TruthTable (V : Type) where
  imp : V → V → V
  neg : V → V
  des : V → Bool

/-- The value of a formula under a table and an assignment of values to its variables. -/
def Form.val {V : Type} (m : TruthTable V) (v : ℕ → V) : Form → V
  | .var n => v n
  | .neg f => m.neg (f.val m v)
  | .and f g => m.neg (m.imp (f.val m v) (m.neg (g.val m v)))
  | .or f g => m.imp (m.neg (f.val m v)) (g.val m v)
  | .imp f g => m.imp (f.val m v) (g.val m v)

theorem Form.val_subst {V : Type} (m : TruthTable V) (σ : ℕ → Form) (v : ℕ → V) :
    ∀ f : Form, (f.subst σ).val m v = f.val m (fun n => (σ n).val m v)
  | .var _ => rfl
  | .neg f => by simp only [Form.subst, Form.val, f.val_subst m σ v]
  | .and f g => by simp only [Form.subst, Form.val, f.val_subst m σ v, g.val_subst m σ v]
  | .or f g => by simp only [Form.subst, Form.val, f.val_subst m σ v, g.val_subst m σ v]
  | .imp f g => by simp only [Form.subst, Form.val, f.val_subst m σ v, g.val_subst m σ v]

/-- The three schemas, evaluated in a table. -/
theorem val_axK {V : Type} (m : TruthTable V) (v : ℕ → V) :
    axK.val m v = m.imp (v 0) (m.imp (v 1) (v 0)) := rfl

theorem val_axS {V : Type} (m : TruthTable V) (v : ℕ → V) :
    axS.val m v = m.imp (m.imp (v 0) (m.imp (v 1) (v 2)))
      (m.imp (m.imp (v 0) (v 1)) (m.imp (v 0) (v 2))) := rfl

theorem val_axCP {V : Type} (m : TruthTable V) (v : ℕ → V) :
    axCP.val m v = m.imp (m.imp (m.neg (v 1)) (m.neg (v 0))) (m.imp (v 0) (v 1)) := rfl

/-! ## Provability without one schema -/

/-- `f` can be proved from instances of the schemas other than `k`, by modus ponens. -/
inductive ProvableWithout (k : Fin 3) : Form → Prop
  | ax (j : Fin 3) (hj : j ≠ k) (a b c : Form) : ProvableWithout k ((schema j).subst (sub3 a b c))
  | mp {p q : Form} : ProvableWithout k p → ProvableWithout k (.imp p q) → ProvableWithout k q

/-- Proofs without a schema are proofs. -/
theorem ProvableWithout.provable {k : Fin 3} {f : Form} (h : ProvableWithout k f) :
    Provable f := by
  induction h with
  | ax j _ a b c => exact Provable.ax j a b c
  | mp _ _ ihp ihpq => exact Provable.mp ihp ihpq

/-- Each schema, with `A`, `B`, `C` for its letters, is one of its own instances: in the full
system it is provable. -/
theorem schema_provable (k : Fin 3) : Provable (schema k) := by
  have h := Provable.ax k fA fB fC
  fin_cases k <;> exact h

/-- **Tables bound what is provable**: if the schemas other than `k` are designated under every
assignment, and modus ponens keeps designated values designated, then everything provable
without `k` is designated under every assignment. -/
theorem TruthTable.designated {V : Type} (m : TruthTable V) {k : Fin 3}
    (hax : ∀ j, j ≠ k → ∀ v, m.des ((schema j).val m v) = true)
    (hmp : ∀ a b, m.des a = true → m.des (m.imp a b) = true → m.des b = true)
    {f : Form} (h : ProvableWithout k f) (v : ℕ → V) : m.des (f.val m v) = true := by
  induction h with
  | ax j hj a b c => rw [Form.val_subst]; exact hax j hj _
  | mp _ _ ihp ihpq => exact hmp _ _ ihp ihpq

/-- **A table proves independence**: if, besides the conditions above, schema `k` takes an
undesignated value under some assignment, it is not provable without itself. -/
theorem TruthTable.independent {V : Type} (m : TruthTable V) {k : Fin 3}
    (hax : ∀ j, j ≠ k → ∀ v, m.des ((schema j).val m v) = true)
    (hmp : ∀ a b, m.des a = true → m.des (m.imp a b) = true → m.des b = true)
    (v : ℕ → V) (hk : m.des ((schema k).val m v) = false) : ¬ ProvableWithout k (schema k) :=
  fun h => by rw [m.designated hax hmp h v] at hk; exact Bool.noConfusion hk

/-! ## The three tables -/

/-- For CP: ordinary truth values, with `¬x` always false. -/
def tableCP : TruthTable Bool where
  imp a b := !a || b
  neg _ := false
  des a := a

/-- For K: values `0, 1, 2`, `0` designated.

| `a → b` | b = 0 | 1 | 2 |      | `¬a` |
|---|---|---|---|---|---|
| a = 0 | 0 | 1 | 1 | | 1 |
| 1 | 0 | 0 | 0 | | 0 |
| 2 | 0 | 1 | 0 | | 2 | -/
def tableK : TruthTable (Fin 3) where
  imp a b := match a.val, b.val with
    | 0, 0 => 0 | 0, _ => 1 | 1, _ => 0 | _, 1 => 1 | _, _ => 0
  neg a := match a.val with
    | 0 => 1 | 1 => 0 | _ => 2
  des a := a.val == 0

/-- For S: values `0, 1, 2`, `0` designated.

| `a → b` | b = 0 | 1 | 2 |      | `¬a` |
|---|---|---|---|---|---|
| a = 0 | 0 | 1 | 1 | | 2 |
| 1 | 0 | 0 | 0 | | 0 |
| 2 | 0 | 0 | 1 | | 2 | -/
def tableS : TruthTable (Fin 3) where
  imp a b := match a.val, b.val with
    | 0, 0 => 0 | 0, _ => 1 | 1, _ => 0 | _, 2 => 1 | _, _ => 0
  neg a := match a.val with
    | 1 => 0 | _ => 2
  des a := a.val == 0

/-- **CP is independent** of K and S. -/
theorem CP_independent : ¬ ProvableWithout 2 axCP :=
  tableCP.independent (k := 2)
    (fun j hj v => by
      match j, hj with
      | 0, _ =>
        rw [show schema 0 = axK from rfl, val_axK]
        generalize v 0 = a; generalize v 1 = b
        revert a b; decide +kernel
      | 1, _ =>
        rw [show schema 1 = axS from rfl, val_axS]
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
        revert a b c; decide +kernel
      | 2, h => exact absurd rfl h)
    (by decide +kernel) (fun n => if n = 0 then true else false) (by decide +kernel)

/-- **K is independent** of S and CP. -/
theorem K_independent : ¬ ProvableWithout 0 axK :=
  tableK.independent (k := 0)
    (fun j hj v => by
      match j, hj with
      | 1, _ =>
        rw [show schema 1 = axS from rfl, val_axS]
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
        revert a b c; decide +kernel
      | 2, _ =>
        rw [show schema 2 = axCP from rfl, val_axCP]
        generalize v 0 = a; generalize v 1 = b
        revert a b; decide +kernel)
    (by decide +kernel) (fun n => if n = 0 then 2 else 0) (by decide +kernel)

/-- **S is independent** of K and CP. -/
theorem S_independent : ¬ ProvableWithout 1 axS :=
  tableS.independent (k := 1)
    (fun j hj v => by
      match j, hj with
      | 0, _ =>
        rw [show schema 0 = axK from rfl, val_axK]
        generalize v 0 = a; generalize v 1 = b
        revert a b; decide +kernel
      | 2, _ =>
        rw [show schema 2 = axCP from rfl, val_axCP]
        generalize v 0 = a; generalize v 1 = b
        revert a b; decide +kernel)
    (by decide +kernel) (fun n => if n = 1 then 0 else 2) (by decide +kernel)

/-! ## Two values are not enough for K and S -/

/-- A table for `→` on two values, from its four entries. -/
def imp2 (i00 i01 i10 i11 : Bool) (a b : Bool) : Bool :=
  match a, b with
  | false, false => i00 | false, true => i01 | true, false => i10 | true, true => i11

/-- A function on two values, from its two entries. -/
def un2 (u0 u1 : Bool) (a : Bool) : Bool :=
  match a with
  | false => u0 | true => u1

/-- Modus ponens keeps designated values designated. -/
abbrev MPOk (I : Bool → Bool → Bool) (D : Bool → Bool) : Prop :=
  ∀ a b, D a = true → D (I a b) = true → D b = true

abbrev KOk (I : Bool → Bool → Bool) (D : Bool → Bool) : Prop :=
  ∀ a b, D (I a (I b a)) = true

abbrev SOk (I : Bool → Bool → Bool) (D : Bool → Bool) : Prop :=
  ∀ a b c, D (I (I a (I b c)) (I (I a b) (I a c))) = true

abbrev CPOk (I : Bool → Bool → Bool) (N D : Bool → Bool) : Prop :=
  ∀ a b, D (I (I (N b) (N a)) (I a b)) = true

/-- All 256 two-valued tables, checked by the kernel. -/
theorem two_values_K_check : ∀ i00 i01 i10 i11 n0 n1 d0 d1 : Bool,
    MPOk (imp2 i00 i01 i10 i11) (un2 d0 d1) → SOk (imp2 i00 i01 i10 i11) (un2 d0 d1) →
      CPOk (imp2 i00 i01 i10 i11) (un2 n0 n1) (un2 d0 d1) →
      KOk (imp2 i00 i01 i10 i11) (un2 d0 d1) := by
  decide +kernel

theorem two_values_S_check : ∀ i00 i01 i10 i11 n0 n1 d0 d1 : Bool,
    MPOk (imp2 i00 i01 i10 i11) (un2 d0 d1) → KOk (imp2 i00 i01 i10 i11) (un2 d0 d1) →
      CPOk (imp2 i00 i01 i10 i11) (un2 n0 n1) (un2 d0 d1) →
      SOk (imp2 i00 i01 i10 i11) (un2 d0 d1) := by
  decide +kernel

/-- Every two-valued table is given by its entries. -/
theorem TruthTable.eq_tab (m : TruthTable Bool) :
    m.imp = imp2 (m.imp false false) (m.imp false true) (m.imp true false) (m.imp true true) ∧
      m.neg = un2 (m.neg false) (m.neg true) ∧ m.des = un2 (m.des false) (m.des true) := by
  refine ⟨funext fun a => funext fun b => ?_, funext fun a => ?_, funext fun a => ?_⟩ <;>
    cases a <;> (try cases b) <;> rfl

/-- The assignment `0 ↦ a`, `1 ↦ b`, `2 ↦ c`. -/
def asg3 {V : Type} (a b c : V) (n : ℕ) : V := if n = 0 then a else if n = 1 then b else c

/-- **Two values cannot show K independent**: under any two-valued table in which S and CP are
designated and modus ponens keeps designated values designated, K is designated too. -/
theorem two_values_not_enough_K (m : TruthTable Bool)
    (hmp : ∀ a b, m.des a = true → m.des (m.imp a b) = true → m.des b = true)
    (hS : ∀ v, m.des (axS.val m v) = true) (hCP : ∀ v, m.des (axCP.val m v) = true)
    (v : ℕ → Bool) : m.des (axK.val m v) = true := by
  have h := two_values_K_check (m.imp false false) (m.imp false true) (m.imp true false)
    (m.imp true true) (m.neg false) (m.neg true) (m.des false) (m.des true)
  obtain ⟨hI, hN, hD⟩ := m.eq_tab
  rw [← hI, ← hN, ← hD] at h
  exact h hmp (fun a b c => hS (asg3 a b c)) (fun a b => hCP (asg3 a b a)) (v 0) (v 1)

/-- **Two values cannot show S independent** either. -/
theorem two_values_not_enough_S (m : TruthTable Bool)
    (hmp : ∀ a b, m.des a = true → m.des (m.imp a b) = true → m.des b = true)
    (hK : ∀ v, m.des (axK.val m v) = true) (hCP : ∀ v, m.des (axCP.val m v) = true)
    (v : ℕ → Bool) : m.des (axS.val m v) = true := by
  have h := two_values_S_check (m.imp false false) (m.imp false true) (m.imp true false)
    (m.imp true true) (m.neg false) (m.neg true) (m.des false) (m.des true)
  obtain ⟨hI, hN, hD⟩ := m.eq_tab
  rw [← hI, ← hN, ← hD] at h
  exact h hmp (fun a b => hK (asg3 a b a)) (fun a b => hCP (asg3 a b a)) (v 0) (v 1) (v 2)

end Ant
