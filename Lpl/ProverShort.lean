import Lpl.Prover
import Std.Data.HashMap

/-!
# Shorter proofs from the prover

`prove` (`Lpl/Prover.lean`) is proved correct, but its derivations are long: the deduction
program rewrites *every* line `f` as `P → f`, in five lines, even the hundreds of lines of lemma
instances that do not depend on the assumption `P` at all. Here, two improvements:

* **`deduceS`**, the classic economical deduction: a line that does not depend on `P` is copied
  as it is, and `P → f` is built from it (K and one step of modus ponens) only if a later line
  that depends on `P` needs it. Only the lines that depend on `P` go through S.
* **`compact`**: a line whose formula already appeared is dropped (references go to the first
  copy), then every line the last line does not need is dropped, and the rest renumbered.

**`proverS`** builds its proof with these (`proveS`), checks it with the original checker
`checkDeriv`, and returns it if it passes, falling back to `prover` otherwise. The improvements
themselves are not proved correct; the check makes that unnecessary. **`proverS_sound`** and
**`proverS_isSome_iff`** hold just as for `prover`: whatever it returns is a derivation of `f`
that `checkDeriv` accepts, and it returns one exactly when `f` is provable.

Standard axioms only.
-/

namespace Ant

deriving instance Hashable for Form

instance : Inhabited Form := ⟨.var 0⟩
instance : Inhabited HJust := ⟨.hyp⟩

/-! ## Economical deduction -/

/-- The state of `deduceS`: the output so far, and for each input line whether it depends on
the assumption, where it is in the output (`f` if it does not depend on the assumption,
`P → f` if it does), and where `P → f` is if it has been built for a line that does not. -/
structure DState where
  out : Array (Form × HJust) := #[]
  dep : Array Bool := #[]
  pos : Array ℕ := #[]
  lifted : Array (Option ℕ) := #[]

/-- A line that does not depend on the assumption: copied as it is. -/
def DState.indep (s : DState) (l : Form × HJust) : DState :=
  { s with out := s.out.push l, dep := s.dep.push false, pos := s.pos.push s.out.size,
           lifted := s.lifted.push none }

/-- Where `P → f` is for input line `i`, building it from `f` with K if needed. -/
def DState.lift (P : Form) (fs : Array Form) (s : DState) (i : ℕ) : DState × ℕ :=
  if s.dep.getD i false then (s, s.pos.getD i 0)
  else match s.lifted.getD i none with
    | some k => (s, k)
    | none =>
      let f := fs.getD i P
      let b := s.out.size
      let out := (s.out.push (.imp f (.imp P f), .ax 0 f P f)).push
        (.imp P f, .mp (s.pos.getD i 0) b)
      ({ s with out := out, lifted := s.lifted.set! i (some (b + 1)) }, b + 1)

/-- One input line. -/
def DState.step (P : Form) (fs : Array Form) (s : DState) : Form × HJust → DState
  | (f, .hyp) =>
    if f = P then
      let b := s.out.size
      { s with out := s.out ++ (idBlock P b).toArray, dep := s.dep.push true,
               pos := s.pos.push (b + 4), lifted := s.lifted.push none }
    else s.indep (f, .hyp)
  | (f, .ax k a c e) => s.indep (f, .ax k a c e)
  | (f, .mp i j) =>
    if !(s.dep.getD i false) && !(s.dep.getD j false) then
      s.indep (f, .mp (s.pos.getD i 0) (s.pos.getD j 0))
    else
      let (s₁, a) := s.lift P fs i
      let (s₂, bq) := s₁.lift P fs j
      let p := fs.getD i P
      let b := s₂.out.size
      let sInst := Form.imp (.imp P (.imp p f)) (.imp (.imp P p) (.imp P f))
      let out := ((s₂.out.push (sInst, .ax 1 P p f)).push
        (.imp (.imp P p) (.imp P f), .mp bq b)).push (.imp P f, .mp a (b + 1))
      { s₂ with out := out, dep := s₂.dep.push true, pos := s₂.pos.push (b + 2),
                lifted := s₂.lifted.push none }

/-- **Economical deduction**: from a derivation from `P :: Γ`, one from `Γ` ending in
`P →` its last line. -/
def deduceS (P : Form) (d : List (Form × HJust)) : List (Form × HJust) :=
  let fs := (d.map Prod.fst).toArray
  let s := d.foldl (DState.step P fs) {}
  if fs.size = 0 then [] else
  if s.dep.getD (fs.size - 1) false then s.out.toList
  else
    -- the last line does not depend on `P`: end with `P →` it, built afresh
    let f := fs.getD (fs.size - 1) P
    let k := s.pos.getD (fs.size - 1) 0
    let b := s.out.size
    ((s.out.push (.imp f (.imp P f), .ax 0 f P f)).push (.imp P f, .mp k b)).toList

/-! ## Compaction -/

/-- **Compaction**: drop repeated formulas and the lines the last line does not need. -/
def compact (d : List (Form × HJust)) : List (Form × HJust) := Id.run do
  let a := d.toArray
  let n := a.size
  if n = 0 then return d
  -- the first line with each formula
  let mut first : Std.HashMap Form ℕ := {}
  let mut canon : Array ℕ := Array.mkEmpty n
  for k in [0:n] do
    let f := a[k]!.1
    match first.get? f with
    | some i => canon := canon.push i
    | none =>
      first := first.insert f k
      canon := canon.push k
  -- the lines the last line needs, found backwards
  let mut need : Array Bool := Array.replicate n false
  need := need.set! (canon.getD (n - 1) 0) true
  for k' in [0:n] do
    let k := n - 1 - k'
    if need[k]! then
      match a[k]!.2 with
      | HJust.mp i j => need := (need.set! (canon.getD i 0) true).set! (canon.getD j 0) true
      | _ => pure ()
  -- renumber
  let mut newIdx : Array ℕ := Array.mkEmpty n
  let mut cnt := 0
  for k in [0:n] do
    newIdx := newIdx.push cnt
    if need[k]! then cnt := cnt + 1
  let mut out : Array (Form × HJust) := #[]
  for k in [0:n] do
    if need[k]! then
      let (f, j) := a[k]!
      let j' := match j with
        | HJust.mp i jj =>
          HJust.mp (newIdx.getD (canon.getD i 0) 0) (newIdx.getD (canon.getD jj 0) 0)
        | j => j
      out := out.push (f, j')
  return out.toList

/-! ## The shorter prover -/

/-- `tautD` with economical deduction and compaction at every step. -/
def tautS (f : Form) : List ℕ → (ℕ → Bool) → List (Form × HJust)
  | [], x => compact (kalmarD x f)
  | n :: rest, x =>
    compact (mpD (deduceS (.neg (.var n)) (tautS f rest (Function.update x n false)))
      (mpD (deduceS (.var n) (tautS f rest (Function.update x n true)))
        (impCasesD (.var n) f) (.imp (.imp (.neg (.var n)) f) f)) f)

/-- A short proof of a tautology (not proved correct: `proverS` checks it). -/
def proveS (f : Form) : List (Form × HJust) := tautS f f.varsL fun _ => false

/-- **The shorter prover**: the short proof if `checkDeriv` accepts it, otherwise `prover`'s. -/
def proverS (f : Form) : Option (List (Form × Just)) :=
  if checkDeriv [] (plainD (proveS f)) = true ∧
      ((plainD (proveS f)).map Prod.fst).getLast? = some f then
    some (plainD (proveS f))
  else prover f

/-- **Whatever `proverS` returns is a derivation of `f` accepted by `checkDeriv`.** -/
theorem proverS_sound {f : Form} {d : List (Form × Just)} (h : proverS f = some d) :
    checkDeriv [] d = true ∧ (d.map Prod.fst).getLast? = some f := by
  unfold proverS at h
  split at h
  · rename_i hc
    cases h
    exact hc
  · exact prover_sound h

/-- **For formulas built from `→` and `¬`, `proverS` returns a derivation exactly when the
formula is provable.** -/
theorem proverS_isSome_iff {f : Form} (hf : f.ImpNeg) :
    (proverS f).isSome = true ↔ Provable f := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨hc, hl⟩ := proverS_sound hd
    exact checkDeriv_sound [] d (by simp) hc f (List.mem_of_getLast? hl)
  · intro h
    unfold proverS
    split
    · rfl
    · exact (prover_isSome_iff hf).2 h

end Ant
