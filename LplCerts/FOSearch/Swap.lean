/-
A first-order proof found by `tools/fo_search.py`:

    (forall x. forall y. R(x,y)) -> forall y. forall x. R(x,y)

A proof for people, following the proof the search found (the derivation
below is a Hilbert proof of the same formula):

    Assume ∀x ∀y R(x, y).
    Let a be arbitrary.
    Let b be arbitrary.
    R(b, a): by ∀x ∀y R(x, y) at b, a.
    This proves (∀x ∀y R(x, y)) → ∀x ∀y R(y, x).

The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks
(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.
Generated: do not edit.
-/
import Lpl.FOL

namespace Ant.FOL
-- (forall x. forall y. R(x,y)) -> forall y. forall x. R(x,y)
-- found by tools/fo_search.py: 13 lines, 19 formulas, checked in 1 chunks

def searchSwapF0 : Formula := .atom 1 [1, 0]
def searchSwapF1 : Formula := .all searchSwapF0
def searchSwapF2 : Formula := .all searchSwapF1
def searchSwapF3 : Formula := .imp searchSwapF2 searchSwapF1
def searchSwapF4 : Formula := .atom 1 [0, 1]
def searchSwapF5 : Formula := .imp searchSwapF1 searchSwapF4
def searchSwapF6 : Formula := .imp searchSwapF2 searchSwapF5
def searchSwapF7 : Formula := .imp searchSwapF5 searchSwapF6
def searchSwapF8 : Formula := .imp searchSwapF2 searchSwapF4
def searchSwapF9 : Formula := .imp searchSwapF3 searchSwapF8
def searchSwapF10 : Formula := .imp searchSwapF6 searchSwapF9
def searchSwapF11 : Formula := .all searchSwapF8
def searchSwapF12 : Formula := .all searchSwapF4
def searchSwapF13 : Formula := .imp searchSwapF2 searchSwapF12
def searchSwapF14 : Formula := .imp searchSwapF11 searchSwapF13
def searchSwapF15 : Formula := .all searchSwapF13
def searchSwapF16 : Formula := .all searchSwapF12
def searchSwapF17 : Formula := .imp searchSwapF2 searchSwapF16
def searchSwapF18 : Formula := .imp searchSwapF15 searchSwapF17

set_option maxRecDepth 100000 in
def searchSwapC0 : List (Formula × Just) := [
  (searchSwapF3, .allE searchSwapF1 0),
  (searchSwapF5, .allE searchSwapF0 1),
  (searchSwapF7, .prop 0 searchSwapF5 searchSwapF2 searchSwapF5),
  (searchSwapF6, .mp 1 2),
  (searchSwapF10, .prop 1 searchSwapF2 searchSwapF1 searchSwapF4),
  (searchSwapF9, .mp 3 4),
  (searchSwapF8, .mp 0 5),
  (searchSwapF11, .gen 6),
  (searchSwapF14, .allD searchSwapF2 searchSwapF4),
  (searchSwapF13, .mp 7 8),
  (searchSwapF15, .gen 9),
  (searchSwapF18, .allD searchSwapF2 searchSwapF12),
  (searchSwapF17, .mp 10 11)]

def searchSwapP0 : List Formula := []

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 13 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok0 : checkDeriv searchSwapP0 searchSwapC0 = true := by decide +kernel

def searchSwapT0 : List (Formula × Just) := searchSwapC0

theorem searchSwap_tail0 : checkDeriv searchSwapP0 searchSwapT0 = true := searchSwap_ok0

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchSwap_checks : Derives searchSwapT0 searchSwapF17 :=
  ⟨searchSwap_tail0, by decide +kernel⟩

end Ant.FOL
