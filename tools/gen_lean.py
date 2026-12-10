"""Generate Lpl/Checker3.lean from the compiler's output (tree3.json)."""
import json, sys
data = json.load(open(sys.argv[1]))
cells, results = data["cells"], data["results"]
B = lambda k: "true" if k == "1" else "false"
def fs(cs):
    return "{" + ", ".join(f"({x}, {y})" for x, y in cs) + "}" if cs else "∅"

out = []
out.append('''import Lpl.Checker2

/-!
# Milestone 3: the ant checks a satisfiability proof (3 bits)

The formula `phi3 a b c = (a ∨ b) ∧ (¬a ∨ c) ∧ (¬b ∨ ¬c)`. A "proof that it is satisfiable" is
an assignment `(a, b, c)`. The ant checks it: the assignment is written into the grid as switch
cells (one set of cells per bit, black if the bit is `true`), and the ant's verdict is the
direction of the highway it finally runs away on.

**`checker3_spec`: for every assignment, the ant ends on a highway, and it runs north-west if
and only if the assignment satisfies `phi3`.**

The layout was produced by a compiler (a decision tree: bit `a` at the root, then `b`, then `c`;
`c` is written on several routes, including two cells for a U-turn), and all 8 inputs are
verified here.

Trust: the all-`false` input is checked by Lean's kernel. The others replay up to tens of
thousands of ant steps and use `native_decide`.
-/

set_option linter.style.native false

namespace Ant

/-- The formula being checked. -/
def phi3 (a b c : Bool) : Bool := (a || b) && (!a || c) && (!b || !c)
''')
for v in "abc":
    out.append(f"/-- Switch cells for bit `{v}` (black iff `{v} = true`). -/\n"
               f"def cells3{v.upper()} : Finset Pos := {fs(cells[v])}\n")
out.append('''/-- The checker with the assignment `(a, b, c)` written into the grid. -/
def checker3 (a b c : Bool) : State :=
  seedWith ((if a then cells3A else ∅) ∪ (if b then cells3B else ∅) ∪ (if c then cells3C else ∅))

/-- The verdict "valid": the highway runs north-west. -/
def northWest : Pos := (-2, 2)
''')
for k in sorted(results):
    r = results[k]
    tac = "decide +kernel" if r["T"] == 0 else "native_decide"
    out.append(f"theorem checker3_cert_{k} : Cert (checker3 {B(k[0])} {B(k[1])} {B(k[2])}) {r['T']} 104 {r['m']} := by\n  {tac}\n")
out.append('''/-- **The ant checks satisfiability proofs for `phi3`**: for every assignment the ant ends on a
highway, and that highway runs north-west if and only if the assignment satisfies the formula. -/
theorem checker3_spec (a b c : Bool) : ∃ T, IsHighway (checker3 a b c) T 104 ∧
    ((run (T + 104) (checker3 a b c)).pos - (run T (checker3 a b c)).pos = northWest ↔
      phi3 a b c = true) := by
  cases a <;> cases b <;> cases c''')
for k in sorted(results):
    r = results[k]
    tac = "decide +kernel" if r["T"] == 0 else "native_decide"
    out.append(f"  · exact ⟨{r['T']}, cert_sound checker3_cert_{k}, by {tac}⟩")
out.append("\nend Ant\n")
open(sys.argv[2], "w").write("\n".join(out))
print("wrote", sys.argv[2])
