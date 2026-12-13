import Lpl.Hilbert

/-!
# Shortest proofs, found by search and checked by Lean

`tools/proof_search.py` searches for shortest proofs in the Hilbert system of
`Lpl/Hilbert.lean`. Allowing any formulas makes the search space infinite, so a search runs over
a **menu** of building blocks (the formulas substituted into the schemas). Given a menu, all
derivable formulas lie in a finite universe, and Knuth's generalisation of Dijkstra's algorithm
finds a proof of minimum size built from the menu. Menus can be harvested from the bloated proof
that the deduction theorem produces, so the search **optimises** that proof.

The proofs below were found by the tool; Lean checks them.

* **`dnElimOpt_checks`**: `¬¬A → A` in 20 lines (the deduction theorem's proof has 26).
* **`dnIntroOpt_checks`**: `A → ¬¬A` in 22 lines (28).
* **`syllogismOpt_checks`**: `(A → B) → ((B → C) → (A → C))` in 15 lines (161).
* **`negImpAnyOpt_checks`**: `¬A → (A → B)` in 7 lines (71).

Optimality, relative to a menu:

* `MenuTree menu f n`: a proof tree of size `n` for `f`, built from axiom instances whose
  substituted formulas come from `menu`.
* **`CostCert`** and **`cert_lower_bound`**: a table of costs over a universe of formulas that is
  closed under taking conclusions, gives every axiom instance cost at most 1, and satisfies
  Knuth's inequality `cost q ≤ cost p + cost (p → q) + 1`, is a lower bound on the size of every
  proof tree. Such a table certifies optimality, and checking it is finite.
* **`id_optimal`**: with the menu `A, A → A`, the cost table produced by the tool (26 formulas)
  passes the check, so **every proof of `A → A` from that menu has size at least 5**, and the
  classic proof has size 5 (`id_tree`).

The other optima (20, 22 and 15 lines) are found by the search but not certified here: their
universes have about 4 000, 5 000 and 500 000 formulas.

Standard axioms only.
-/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

/-! ## The optimised proofs -/

/-- `¬¬A → A` in 20 lines. -/
def dnElimOpt : List (Form × Just) :=
  [(∼∼fA ⇒ ∼∼∼∼fA ⇒ ∼∼fA,
      .ax 0 (∼∼fA) (∼∼∼∼fA) (fA)),
    (∼∼fA ⇒ (∼∼∼∼fA ⇒ ∼∼fA) ⇒ ∼∼fA,
      .ax 0 (∼∼fA) (∼∼∼∼fA ⇒ ∼∼fA) (fA)),
    ((∼∼fA ⇒ (∼∼∼∼fA ⇒ ∼∼fA) ⇒ ∼∼fA) ⇒ (∼∼fA ⇒ ∼∼∼∼fA ⇒ ∼∼fA) ⇒ ∼∼fA ⇒ ∼∼fA,
      .ax 1 (∼∼fA) (∼∼∼∼fA ⇒ ∼∼fA) (∼∼fA)),
    ((∼∼fA ⇒ ∼∼∼∼fA ⇒ ∼∼fA) ⇒ ∼∼fA ⇒ ∼∼fA,
      .mp 1 2),
    (∼∼fA ⇒ ∼∼fA,
      .mp 0 3),
    ((∼∼∼∼fA ⇒ ∼∼fA) ⇒ ∼fA ⇒ ∼∼∼fA,
      .ax 2 (∼fA) (∼∼∼fA) (fA)),
    (((∼∼∼∼fA ⇒ ∼∼fA) ⇒ ∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ (∼∼∼∼fA ⇒ ∼∼fA) ⇒ ∼fA ⇒ ∼∼∼fA,
      .ax 0 ((∼∼∼∼fA ⇒ ∼∼fA) ⇒ ∼fA ⇒ ∼∼∼fA) (∼∼fA) (fA)),
    (∼∼fA ⇒ (∼∼∼∼fA ⇒ ∼∼fA) ⇒ ∼fA ⇒ ∼∼∼fA,
      .mp 5 6),
    ((∼∼fA ⇒ (∼∼∼∼fA ⇒ ∼∼fA) ⇒ ∼fA ⇒ ∼∼∼fA) ⇒ (∼∼fA ⇒ ∼∼∼∼fA ⇒ ∼∼fA) ⇒ ∼∼fA ⇒ ∼fA ⇒ ∼∼∼fA,
      .ax 1 (∼∼fA) (∼∼∼∼fA ⇒ ∼∼fA) (∼fA ⇒ ∼∼∼fA)),
    ((∼∼fA ⇒ ∼∼∼∼fA ⇒ ∼∼fA) ⇒ ∼∼fA ⇒ ∼fA ⇒ ∼∼∼fA,
      .mp 7 8),
    (∼∼fA ⇒ ∼fA ⇒ ∼∼∼fA,
      .mp 0 9),
    ((∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ fA,
      .ax 2 (∼∼fA) (fA) (fA)),
    (((∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ fA) ⇒ ∼∼fA ⇒ (∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ fA,
      .ax 0 ((∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ fA) (∼∼fA) (fA)),
    (∼∼fA ⇒ (∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ fA,
      .mp 11 12),
    ((∼∼fA ⇒ (∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ fA) ⇒ (∼∼fA ⇒ ∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ ∼∼fA ⇒ fA,
      .ax 1 (∼∼fA) (∼fA ⇒ ∼∼∼fA) (∼∼fA ⇒ fA)),
    ((∼∼fA ⇒ ∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ ∼∼fA ⇒ fA,
      .mp 13 14),
    (∼∼fA ⇒ ∼∼fA ⇒ fA,
      .mp 10 15),
    ((∼∼fA ⇒ ∼∼fA ⇒ fA) ⇒ (∼∼fA ⇒ ∼∼fA) ⇒ ∼∼fA ⇒ fA,
      .ax 1 (∼∼fA) (∼∼fA) (fA)),
    ((∼∼fA ⇒ ∼∼fA) ⇒ ∼∼fA ⇒ fA,
      .mp 16 17),
    (∼∼fA ⇒ fA,
      .mp 4 18)]

/-- `A → ¬¬A` in 22 lines. -/
def dnIntroOpt : List (Form × Just) :=
  [(∼∼∼fA ⇒ ∼∼∼∼∼fA ⇒ ∼∼∼fA,
      .ax 0 (∼∼∼fA) (∼∼∼∼∼fA) (fA)),
    (∼∼∼fA ⇒ (∼∼∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼∼fA,
      .ax 0 (∼∼∼fA) (∼∼∼∼∼fA ⇒ ∼∼∼fA) (fA)),
    ((∼∼∼fA ⇒ (∼∼∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼∼fA) ⇒ (∼∼∼fA ⇒ ∼∼∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼∼∼fA,
      .ax 1 (∼∼∼fA) (∼∼∼∼∼fA ⇒ ∼∼∼fA) (∼∼∼fA)),
    ((∼∼∼fA ⇒ ∼∼∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼∼∼fA,
      .mp 1 2),
    (∼∼∼fA ⇒ ∼∼∼fA,
      .mp 0 3),
    ((∼∼∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ ∼∼∼∼fA,
      .ax 2 (∼∼fA) (∼∼∼∼fA) (fA)),
    (((∼∼∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ ∼∼∼∼fA) ⇒ ∼∼∼fA ⇒ (∼∼∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ ∼∼∼∼fA,
      .ax 0 ((∼∼∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ ∼∼∼∼fA) (∼∼∼fA) (fA)),
    (∼∼∼fA ⇒ (∼∼∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ ∼∼∼∼fA,
      .mp 5 6),
    ((∼∼∼fA ⇒ (∼∼∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼fA ⇒ ∼∼∼∼fA) ⇒ (∼∼∼fA ⇒ ∼∼∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼∼fA ⇒ ∼∼∼∼fA,
      .ax 1 (∼∼∼fA) (∼∼∼∼∼fA ⇒ ∼∼∼fA) (∼∼fA ⇒ ∼∼∼∼fA)),
    ((∼∼∼fA ⇒ ∼∼∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼∼fA ⇒ ∼∼∼∼fA,
      .mp 7 8),
    (∼∼∼fA ⇒ ∼∼fA ⇒ ∼∼∼∼fA,
      .mp 0 9),
    ((∼∼fA ⇒ ∼∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼fA,
      .ax 2 (∼∼∼fA) (∼fA) (fA)),
    (((∼∼fA ⇒ ∼∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼fA) ⇒ ∼∼∼fA ⇒ (∼∼fA ⇒ ∼∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼fA,
      .ax 0 ((∼∼fA ⇒ ∼∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼fA) (∼∼∼fA) (fA)),
    (∼∼∼fA ⇒ (∼∼fA ⇒ ∼∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼fA,
      .mp 11 12),
    ((∼∼∼fA ⇒ (∼∼fA ⇒ ∼∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼fA) ⇒ (∼∼∼fA ⇒ ∼∼fA ⇒ ∼∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼∼∼fA ⇒ ∼fA,
      .ax 1 (∼∼∼fA) (∼∼fA ⇒ ∼∼∼∼fA) (∼∼∼fA ⇒ ∼fA)),
    ((∼∼∼fA ⇒ ∼∼fA ⇒ ∼∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼∼∼fA ⇒ ∼fA,
      .mp 13 14),
    (∼∼∼fA ⇒ ∼∼∼fA ⇒ ∼fA,
      .mp 10 15),
    ((∼∼∼fA ⇒ ∼∼∼fA ⇒ ∼fA) ⇒ (∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼fA,
      .ax 1 (∼∼∼fA) (∼∼∼fA) (∼fA)),
    ((∼∼∼fA ⇒ ∼∼∼fA) ⇒ ∼∼∼fA ⇒ ∼fA,
      .mp 16 17),
    (∼∼∼fA ⇒ ∼fA,
      .mp 4 18),
    ((∼∼∼fA ⇒ ∼fA) ⇒ fA ⇒ ∼∼fA,
      .ax 2 (fA) (∼∼fA) (fA)),
    (fA ⇒ ∼∼fA,
      .mp 19 20)]

/-- `(A → B) → ((B → C) → (A → C))` in 15 lines. -/
def syllogismOpt : List (Form × Just) :=
  [((fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fB,
      .ax 0 (fA ⇒ fB) (fB ⇒ fC) (fA)),
    ((fB ⇒ fC) ⇒ fA ⇒ fB ⇒ fC,
      .ax 0 (fB ⇒ fC) (fA) (fA)),
    ((fA ⇒ fB ⇒ fC) ⇒ (fA ⇒ fB) ⇒ fA ⇒ fC,
      .ax 1 (fA) (fB) (fC)),
    (((fA ⇒ fB ⇒ fC) ⇒ (fA ⇒ fB) ⇒ fA ⇒ fC) ⇒ (fB ⇒ fC) ⇒ (fA ⇒ fB ⇒ fC) ⇒ (fA ⇒ fB) ⇒ fA ⇒ fC,
      .ax 0 ((fA ⇒ fB ⇒ fC) ⇒ (fA ⇒ fB) ⇒ fA ⇒ fC) (fB ⇒ fC) (fA)),
    ((fB ⇒ fC) ⇒ (fA ⇒ fB ⇒ fC) ⇒ (fA ⇒ fB) ⇒ fA ⇒ fC,
      .mp 2 3),
    (((fB ⇒ fC) ⇒ (fA ⇒ fB ⇒ fC) ⇒ (fA ⇒ fB) ⇒ fA ⇒ fC) ⇒ ((fB ⇒ fC) ⇒ fA ⇒ fB ⇒ fC) ⇒ (fB ⇒ fC) ⇒ (fA ⇒ fB) ⇒ fA ⇒ fC,
      .ax 1 (fB ⇒ fC) (fA ⇒ fB ⇒ fC) ((fA ⇒ fB) ⇒ fA ⇒ fC)),
    (((fB ⇒ fC) ⇒ fA ⇒ fB ⇒ fC) ⇒ (fB ⇒ fC) ⇒ (fA ⇒ fB) ⇒ fA ⇒ fC,
      .mp 4 5),
    ((fB ⇒ fC) ⇒ (fA ⇒ fB) ⇒ fA ⇒ fC,
      .mp 1 6),
    (((fB ⇒ fC) ⇒ (fA ⇒ fB) ⇒ fA ⇒ fC) ⇒ ((fB ⇒ fC) ⇒ fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fC,
      .ax 1 (fB ⇒ fC) (fA ⇒ fB) (fA ⇒ fC)),
    (((fB ⇒ fC) ⇒ fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fC,
      .mp 7 8),
    ((((fB ⇒ fC) ⇒ fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fC) ⇒ (fA ⇒ fB) ⇒ ((fB ⇒ fC) ⇒ fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fC,
      .ax 0 (((fB ⇒ fC) ⇒ fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fC) (fA ⇒ fB) (fA)),
    ((fA ⇒ fB) ⇒ ((fB ⇒ fC) ⇒ fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fC,
      .mp 9 10),
    (((fA ⇒ fB) ⇒ ((fB ⇒ fC) ⇒ fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fC) ⇒ ((fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fB) ⇒ (fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fC,
      .ax 1 (fA ⇒ fB) ((fB ⇒ fC) ⇒ fA ⇒ fB) ((fB ⇒ fC) ⇒ fA ⇒ fC)),
    (((fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fB) ⇒ (fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fC,
      .mp 11 12),
    ((fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fC,
      .mp 0 13)]

/-- `¬A → (A → B)` in 7 lines. -/
def negImpAnyOpt : List (Form × Just) :=
  [(∼fA ⇒ ∼fB ⇒ ∼fA,
      .ax 0 (∼fA) (∼fB) (fA)),
    ((∼fB ⇒ ∼fA) ⇒ fA ⇒ fB,
      .ax 2 (fA) (fB) (fA)),
    (((∼fB ⇒ ∼fA) ⇒ fA ⇒ fB) ⇒ ∼fA ⇒ (∼fB ⇒ ∼fA) ⇒ fA ⇒ fB,
      .ax 0 ((∼fB ⇒ ∼fA) ⇒ fA ⇒ fB) (∼fA) (fA)),
    (∼fA ⇒ (∼fB ⇒ ∼fA) ⇒ fA ⇒ fB,
      .mp 1 2),
    ((∼fA ⇒ (∼fB ⇒ ∼fA) ⇒ fA ⇒ fB) ⇒ (∼fA ⇒ ∼fB ⇒ ∼fA) ⇒ ∼fA ⇒ fA ⇒ fB,
      .ax 1 (∼fA) (∼fB ⇒ ∼fA) (fA ⇒ fB)),
    ((∼fA ⇒ ∼fB ⇒ ∼fA) ⇒ ∼fA ⇒ fA ⇒ fB,
      .mp 3 4),
    (∼fA ⇒ fA ⇒ fB,
      .mp 0 5)]

theorem dnElimOpt_checks : checkDeriv [] dnElimOpt = true ∧ dnElimOpt.length = 20 ∧
    (dnElimOpt.getLast?.map Prod.fst) = some (∼∼fA ⇒ fA) := by decide

theorem dnIntroOpt_checks : checkDeriv [] dnIntroOpt = true ∧ dnIntroOpt.length = 22 ∧
    (dnIntroOpt.getLast?.map Prod.fst) = some (fA ⇒ ∼∼fA) := by decide

theorem syllogismOpt_checks : checkDeriv [] syllogismOpt = true ∧ syllogismOpt.length = 15 ∧
    (syllogismOpt.getLast?.map Prod.fst) = some ((fA ⇒ fB) ⇒ (fB ⇒ fC) ⇒ fA ⇒ fC) := by decide

theorem negImpAnyOpt_checks : checkDeriv [] negImpAnyOpt = true ∧ negImpAnyOpt.length = 7 ∧
    (negImpAnyOpt.getLast?.map Prod.fst) = some (∼fA ⇒ fA ⇒ fB) := by decide

/-! ## Optimality certificates -/

/-- **Proof trees from a menu**, with their size. -/
inductive MenuTree (menu : List Form) : Form → ℕ → Prop
  | ax (k : Fin 3) (a b c : Form) : a ∈ menu → b ∈ menu → c ∈ menu →
      MenuTree menu ((schema k).subst (sub3 a b c)) 1
  | mp {p q : Form} {m n : ℕ} : MenuTree menu p m → MenuTree menu (.imp p q) n →
      MenuTree menu q (m + n + 1)

/-- The cost of a formula in a table (formulas outside the table cost 0). -/
def tableCost (table : List (Form × ℕ)) (f : Form) : ℕ :=
  ((table.find? (·.1 == f)).map Prod.snd).getD 0

/-- The condition on one implication `g = p → q` of the table: its conclusion `q` is in the
table, and Knuth's inequality `cost q ≤ cost p + cost g + 1` holds when `p` is in the table. -/
def ImpOK (table : List (Form × ℕ)) : Form → Prop
  | .imp p q => q ∈ table.map Prod.fst ∧
      (p ∈ table.map Prod.fst → tableCost table q ≤ tableCost table p + tableCost table (.imp p q) + 1)
  | _ => True

instance (table : List (Form × ℕ)) (g : Form) : Decidable (ImpOK table g) := by
  cases g <;> unfold ImpOK <;> infer_instance

/-- **The certificate conditions**, a finite check: every axiom instance from the menu is in the
table with cost at most 1; the table is closed under conclusions; and Knuth's inequality holds. -/
def CostCert (menu : List Form) (table : List (Form × ℕ)) : Prop :=
  (∀ k : Fin 3, ∀ a ∈ menu, ∀ b ∈ menu, ∀ c ∈ menu,
      (schema k).subst (sub3 a b c) ∈ table.map Prod.fst ∧
        tableCost table ((schema k).subst (sub3 a b c)) ≤ 1) ∧
    ∀ g ∈ table.map Prod.fst, ImpOK table g

/-- **A certificate is a lower bound**: every proof tree from the menu has size at least the
cost of its conclusion. -/
theorem cert_lower_bound {menu : List Form} {table : List (Form × ℕ)} (hc : CostCert menu table)
    {f : Form} {n : ℕ} (h : MenuTree menu f n) :
    f ∈ table.map Prod.fst ∧ tableCost table f ≤ n := by
  induction h with
  | ax k a b c ha hb hc' => exact hc.1 k a ha b hb c hc'
  | @mp p q m n _ _ ihp ihpq =>
    obtain ⟨hq, hineq⟩ := hc.2 _ ihpq.1
    exact ⟨hq, by have := hineq ihp.1; omega⟩

/-- The menu for `A → A`. -/
def idMenu : List Form := [fA, fA ⇒ fA]

/-- The cost table produced by `tools/proof_search.py id --cert`. -/
def idTable : List (Form × ℕ) :=
  [(((fA ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA ⇒ fA) ⇒ ((fA ⇒ fA) ⇒ fA ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA ⇒ fA, 1),
    (((fA ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA) ⇒ ((fA ⇒ fA) ⇒ fA ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA, 1),
    (((fA ⇒ fA) ⇒ fA ⇒ fA ⇒ fA) ⇒ ((fA ⇒ fA) ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA ⇒ fA, 1),
    (((fA ⇒ fA) ⇒ fA ⇒ fA) ⇒ ((fA ⇒ fA) ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA, 1),
    (((fA ⇒ fA) ⇒ fA ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA ⇒ fA, 3),
    (((fA ⇒ fA) ⇒ fA ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA, 99),
    (((fA ⇒ fA) ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA ⇒ fA, 3),
    (((fA ⇒ fA) ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA, 5),
    ((fA ⇒ (fA ⇒ fA) ⇒ fA ⇒ fA) ⇒ (fA ⇒ fA ⇒ fA) ⇒ fA ⇒ fA ⇒ fA, 1),
    ((fA ⇒ (fA ⇒ fA) ⇒ fA) ⇒ (fA ⇒ fA ⇒ fA) ⇒ fA ⇒ fA, 1),
    ((fA ⇒ fA ⇒ fA ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA ⇒ fA ⇒ fA, 1),
    ((fA ⇒ fA ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA ⇒ fA, 1),
    ((fA ⇒ fA ⇒ fA) ⇒ fA ⇒ fA ⇒ fA, 99),
    ((fA ⇒ fA ⇒ fA) ⇒ fA ⇒ fA, 3),
    ((fA ⇒ fA) ⇒ (fA ⇒ fA) ⇒ fA ⇒ fA, 1),
    ((fA ⇒ fA) ⇒ fA ⇒ fA ⇒ fA, 1),
    ((fA ⇒ fA) ⇒ fA ⇒ fA, 3),
    ((fA ⇒ fA) ⇒ fA, 99),
    ((∼(fA ⇒ fA) ⇒ ∼(fA ⇒ fA)) ⇒ (fA ⇒ fA) ⇒ fA ⇒ fA, 1),
    ((∼(fA ⇒ fA) ⇒ ∼fA) ⇒ fA ⇒ fA ⇒ fA, 1),
    ((∼fA ⇒ ∼(fA ⇒ fA)) ⇒ (fA ⇒ fA) ⇒ fA, 1),
    ((∼fA ⇒ ∼fA) ⇒ fA ⇒ fA, 1),
    (fA ⇒ (fA ⇒ fA) ⇒ fA, 1),
    (fA ⇒ fA ⇒ fA, 1),
    (fA ⇒ fA, 5),
    (fA, 99)]

theorem idCert : CostCert idMenu idTable := by
  unfold CostCert
  decide +kernel

theorem idTable_cost : tableCost idTable (fA ⇒ fA) = 5 := by decide

/-- The classic proof of `A → A`, as a tree of size 5 from the menu. -/
theorem id_tree : MenuTree idMenu (fA ⇒ fA) 5 :=
  MenuTree.mp (MenuTree.ax 0 fA fA fA (by simp [idMenu]) (by simp [idMenu]) (by simp [idMenu]))
    (MenuTree.mp (MenuTree.ax 0 fA (fA ⇒ fA) fA (by simp [idMenu]) (by simp [idMenu])
      (by simp [idMenu]))
      (MenuTree.ax 1 fA (fA ⇒ fA) fA (by simp [idMenu]) (by simp [idMenu]) (by simp [idMenu])))

/-- **The classic proof of `A → A` is optimal over its menu**: every proof tree from the menu
`A, A → A` has size at least 5, and one has size exactly 5. -/
theorem id_optimal : MenuTree idMenu (fA ⇒ fA) 5 ∧
    ∀ n, MenuTree idMenu (fA ⇒ fA) n → 5 ≤ n := by
  refine ⟨id_tree, fun n h => ?_⟩
  have := (cert_lower_bound idCert h).2
  rw [idTable_cost] at this
  exact this

end Ant
