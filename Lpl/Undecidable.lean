import Lpl.Readout
import Mathlib.Computability.Halting

/-!
# Part 3: the readout and undecidability

The proposed scheme: encode each question as a starting pattern of the ant, and read
the answer as **"the ant settles onto a highway"** (where the readout in G' closes).

Here "question" means a halting question: does program `c` halt on input `n`?
Mathlib proves (`ComputablePred.halting_problem`) that no algorithm answers every
such question.

Main results:

* `no_encoding_of_conjecture`: if the highway conjecture is true (every ant settles),
  then no encoding of halting questions into ants can be read off as "the ant settles".
  The readout would say "settles" for every question.
* `encoding_refutes_conjecture`: the same fact turned around. An encoding that works
  would *disprove* the highway conjecture.
* `settling_undecidable`: if an encoding works, then no algorithm can tell which of
  the encoded ants settle. The undecidability moves into the ants.
-/

namespace Ant

open Nat.Partrec (Code)

/-- The ant started from `s` eventually settles onto a highway. -/
def HasHighway (s : State) : Prop := ∃ T p, IsHighway s T p

/-- **The highway conjecture** (open problem): from every finite starting pattern the
ant eventually settles onto a highway. (A `State` always has finitely many black cells.) -/
def HighwayConjecture : Prop := ∀ s : State, HasHighway s

/-- Program `c` halts on input `n`. -/
def Halts (n : ℕ) (c : Code) : Prop := (c.eval n).Dom

/-- An encoding `e` of halting questions into ants **works** (for input `n`) if
program `c` halts exactly when the ant started from `e c` settles onto a highway. -/
def EncodingWorks (n : ℕ) (e : Code → State) : Prop :=
  ∀ c, Halts n c ↔ HasHighway (e c)

/-- A predicate that is always true is computable. -/
theorem computablePred_true {α : Type*} [Primcodable α] :
    ComputablePred (fun _ : α => True) :=
  ⟨fun _ => instDecidableTrue, by simpa using Computable.const true⟩

/-- **If the highway conjecture holds, no encoding works.** Every ant would settle,
so the readout would answer "halts" for every program, which would make halting
decidable (decided by the algorithm that always says yes). -/
theorem no_encoding_of_conjecture (hc : HighwayConjecture) (n : ℕ) (e : Code → State) :
    ¬ EncodingWorks n e := by
  intro he
  apply ComputablePred.halting_problem n
  have hall : (fun c : Code => (c.eval n).Dom) = fun _ => True :=
    funext fun c => propext ((he c).trans (iff_true_intro (hc (e c))))
  rw [hall]
  exact computablePred_true

/-- **A working encoding would disprove the highway conjecture**: some ant would
never settle. -/
theorem encoding_refutes_conjecture (n : ℕ) (e : Code → State) (he : EncodingWorks n e) :
    ¬ HighwayConjecture :=
  fun hc => no_encoding_of_conjecture hc n e he

/-- **If an encoding works, no algorithm can tell which encoded ants settle.**
The undecidability of halting is carried over into the ants. -/
theorem settling_undecidable (n : ℕ) (e : Code → State) (he : EncodingWorks n e) :
    ¬ ComputablePred (fun c => HasHighway (e c)) := by
  have heq : (fun c => HasHighway (e c)) = fun c : Code => (c.eval n).Dom :=
    funext fun c => propext (he c).symm
  rw [heq]
  exact ComputablePred.halting_problem n

end Ant
