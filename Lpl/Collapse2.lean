import Lpl.Composition
import Lpl.TurnCount

/-!
# Collapsing a path to its G′ factors

Split a route into consecutive pieces, one per component of a checker, say. **Collapse 2**
replaces every piece by its G′ factor, which depends only on the direction the piece starts in
and its number of turns (`Lpl/Composition.lean`), and multiplies the factors in order.

* **`pi_stairElt_flatten`**, **`tag_eq_collapse2`**: however the route is split, the product of
  the collapsed pieces is the route's G′ tag.
* **`pieceTag_mod_four`**: a piece's factor depends only on its number of turns **mod 4** (four
  turns in a row cancel in G′). With the two entry directions, there are only 8 collapsed
  components in all (`pieceTag_values`).
* **`collapse2_mod`**: so a whole path collapses to its list of piece turn counts mod 4.
* **`verdict_of_collapse2`**: the collapsed path still determines the verdict, for every
  compiled checker and every way of splitting its route.

So this is the coarsest collapse that keeps the answer: each component of a checker becomes one
of 8 symbols (entry direction, turns mod 4), and the verdict is read off their product.

Standard axioms only.
-/

namespace Ant

/-- **Collapse 2**: the product, in order, of the G′ factors of the pieces, each starting in the
direction the previous ones end in. -/
def collapse2 : Bool → List (List ℕ) → G'
  | _, [] => 1
  | sw, piece :: rest => pieceTag sw piece.length * collapse2 (dirAfter sw piece) rest

/-- **However the route is split, the collapsed pieces multiply to its G′ image.** -/
theorem pi_stairElt_flatten : ∀ (sw : Bool) (pieces : List (List ℕ)),
    π (stairElt sw pieces.flatten) = collapse2 sw pieces
  | sw, [] => rfl
  | sw, piece :: rest => by
    rw [List.flatten_cons, stairElt_append, map_mul, pi_stairElt, pi_stairElt_flatten _ rest]
    rfl

/-- The route's G′ tag is the product of its collapsed pieces. -/
theorem tag_eq_collapse2 (pieces : List (List ℕ)) : tag pieces.flatten = collapse2 true pieces := by
  rw [tag, finalHead_eq, pi_stairElt_flatten]

/-- Four turns in a row cancel in G′, whichever way the ant starts. -/
theorem four_turns : ∀ sw : Bool, π (stairElt sw [0, 0, 0, 0]) = 1 := by
  intro sw
  rw [show (1 : G') = π 1 from rfl, pi_eq_iff_kappa]
  cases sw <;> decide

theorem dirAfter_four (sw : Bool) : dirAfter sw [0, 0, 0, 0] = sw := by
  simp [dirAfter]

/-- **A piece's factor depends only on its number of turns mod 4.** -/
theorem pieceTag_mod_four (sw : Bool) (n : ℕ) : pieceTag sw n = pieceTag sw (n % 4) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · rw [Nat.mod_eq_of_lt hn]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
      have e : List.replicate (4 + m) 0 = [0, 0, 0, 0] ++ List.replicate m 0 := by
        rw [List.replicate_add]; rfl
      rw [pieceTag, e, stairElt_append, map_mul, four_turns, one_mul, dirAfter_four,
        show (4 + m) % 4 = m % 4 by omega, ← ih m (by omega)]
      rfl

/-- **The 8 collapsed components**: entry direction (south-west `true`, south-east `false`) and
number of turns mod 4, as keys of G′. -/
theorem pieceTag_values :
    (List.map (fun n => κ (stairElt true (List.replicate n 0))) [0, 1, 2, 3]) =
        [(0, 0, 0), (3, 1, 1), (0, 1, 0), (3, 0, 1)] ∧
      (List.map (fun n => κ (stairElt false (List.replicate n 0))) [0, 1, 2, 3]) =
        [(0, 0, 0), (1, 1, 3), (0, 1, 2), (1, 0, 1)] := by
  decide

theorem dirAfter_mod (sw : Bool) (l l' : List ℕ) (h : l.length % 4 = l'.length % 4) :
    dirAfter sw l = dirAfter sw l' := by
  simp only [dirAfter, show l.length % 2 = l'.length % 2 by omega]

/-- **A whole path collapses to its pieces' turn counts mod 4.** -/
theorem collapse2_mod : ∀ (sw : Bool) (ps qs : List (List ℕ)),
    ps.map (fun p => p.length % 4) = qs.map (fun q => q.length % 4) →
      collapse2 sw ps = collapse2 sw qs
  | _, [], [], _ => rfl
  | sw, p :: ps, q :: qs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [collapse2, collapse2, pieceTag_mod_four, h.1, ← pieceTag_mod_four,
      dirAfter_mod sw p q h.1, collapse2_mod _ ps qs h.2]

/-- **The collapsed path still determines the verdict**, for every compiled checker and every
way of splitting its route into pieces. -/
theorem verdict_of_collapse2 (t : BTree) (c : ℕ) (x : ℕ → Bool) (hc : x c = true)
    (pieces : List (List ℕ)) (hp : pieces.flatten = (route t c x).1) :
    t.eval x = decide ((κ' (collapse2 true pieces)).1 = 3) := by
  rw [verdict_of_tag t c x hc, ← hp, tag_eq_collapse2]

end Ant
