import Lpl.CompactChecker

/-!
Export the compact resolution checker's layout as JSON for `tools/run_checker.py`.

    lake env lean tools/ExportLayout.lean > tools/compact_layout.json

The cells come straight from the compiler `compileL` that `ant_checks_resolution_compact` is
about, so the grid the script simulates is the one the theorem covers.
-/

open Ant

def posJson (p : Pos) : String := s!"[{p.1}, {p.2}]"

def bitsString (b : List Bool) : String := String.ofList (b.map fun x => if x then '1' else '0')

def proofString (bits : Fin 21 → Bool) : String := bitsString ((List.finRange 21).map bits)

#eval IO.println <| Id.run do
  let cells := compactLayout.cells true 0 0
  let cellJson := cells.map fun (p, v, pol) =>
    s!"\{\"pos\": {posJson p}, \"var\": {v}, \"pol\": {pol}}"
  -- The seed's cells lie in a small box; listing them by a membership test keeps this computable.
  let box := (List.range 21).flatMap fun i => (List.range 21).map fun j =>
    ((i : ℤ) - 10, (j : ℤ) - 10)
  let seedJson := (box.filter (· ∈ seed.black)).map posJson
  let proofs := Res.validProofs.map fun b => s!"\"{bitsString b}\""
  return "{\n" ++
    "  \"comment\": \"Compact resolution checker (Lpl/CompactChecker.lean), exported by tools/ExportLayout.lean\",\n" ++
    s!"  \"bits\": 21,\n  \"constant_var\": 21,\n" ++
    s!"  \"tree_branch_nodes\": {Res.resTree.size},\n" ++
    s!"  \"seed\": \{\"pos\": {posJson seed.pos}, \"heading\": {seed.heading.val}, " ++
    s!"\"black\": [{", ".intercalate seedJson}]},\n" ++
    s!"  \"shift_accept\": {posJson shiftSE},\n  \"shift_reject\": {posJson seedShift},\n" ++
    s!"  \"valid_proofs\": [{", ".intercalate proofs}],\n" ++
    s!"  \"refutation\": \"{proofString Res.refutation}\",\n" ++
    s!"  \"wrong_pivot\": \"{proofString Res.wrongPivot}\",\n" ++
    s!"  \"cells\": [\n    {",\n    ".intercalate cellJson}\n  ]\n}"
