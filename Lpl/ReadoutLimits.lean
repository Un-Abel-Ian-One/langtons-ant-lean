import Lpl.Undecidable
import Lpl.Barrier2
import Lpl.Ulrich

/-!
# What a readout barrier can say about settling

`no_finite_abelian_readout` (`Lpl/Barrier2.lean`) shows that no additive readout of the grid
through a finite abelian group decides which way the highway runs, and `no_finite_readout`
(`Lpl/U4Barrier.lean`) shows the same kind of thing for derivability from Ulrich's u4. Both are
proofs by contradiction through pigeonhole: two inputs with the **same** readout but **different**
answers. So the argument needs a question with both answers.

That is why it cannot prove the highway conjecture. If the conjecture holds, every ant settles,
"does this ant settle?" has a single answer, and the trivial readout decides it:

* `readoutDecides_const`: a question with one answer for every state is decided by the zero
  readout into the one-element group `ZMod 1` (additive, finite);
* `two_answers_of_not_readoutDecides`: so if no readout decides a question, both answers occur;
* `readoutDecides_settling`: under the highway conjecture, settling is decided by a readout;
* `not_conjecture_of_settling_barrier`: equivalently, a readout barrier for settling would
  **disprove** the conjecture.

The barrier results limit how the conjecture can be proved (no finite abelian summary of the grid
predicts the highway's direction); they cannot supply the contradiction a proof of it needs.

**The boundary.** Every implication here runs from the conjecture, never to it. Encoding a
question into ants, read off as "the ant settles", only works for a question that has a "no"
answer somewhere, and under the conjecture every ant says "yes":

* `no_encoding_two_answers`: under the conjecture, no question with a "no" answer is encoded by
  settling;
* `no_u4_encoding_of_conjecture`, `u4_encoding_refutes_conjecture`: in particular derivability
  from Ulrich's u4 (`p → p` does not follow), side by side with `no_encoding_of_conjecture` for
  halting (`Lpl/Undecidable.lean`);
* **`conjecture_boundary`**: the conjecture implies all three at once: settling is decided by a
  finite readout, and neither halting nor u4-derivability can be encoded as settling.

So a barrier, a working encoding, or any other question with two answers carried by settling
would each **refute** the conjecture; none of them can prove it.

Standard axioms only.
-/

namespace Ant

/-- An additive readout of the grid through a finite abelian group decides `Q`: the readout of
the black cells, followed by some property of the value, gives the answer for every state. -/
def ReadoutDecides (Q : State → Prop) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A) (ψ : Finset Pos → A) (P : A → Prop),
    (∀ S T, Disjoint S T → ψ (S ∪ T) = ψ S + ψ T) ∧ ∀ s : State, Q s ↔ P (ψ s.black)

/-- **A question with a single answer is decided by the trivial readout.** -/
theorem readoutDecides_const (Q : State → Prop) (c : Prop) (h : ∀ s, Q s ↔ c) :
    ReadoutDecides Q :=
  ⟨ZMod 1, inferInstance, inferInstance, fun _ => 0, fun _ => c, fun _ _ _ => (add_zero 0).symm,
    fun s => by simpa using h s⟩

/-- **A readout barrier needs two answers**: if no readout decides `Q`, then `Q` holds for some
state and fails for another. -/
theorem two_answers_of_not_readoutDecides {Q : State → Prop} (h : ¬ ReadoutDecides Q) :
    (∃ s, Q s) ∧ ∃ s, ¬ Q s := by
  constructor
  · by_contra h1
    simp only [not_exists] at h1
    exact h (readoutDecides_const Q False fun s => by simp [h1 s])
  · by_contra h2
    simp only [not_exists, not_not] at h2
    exact h (readoutDecides_const Q True fun s => by simp [h2 s])

/-- **Under the highway conjecture, settling is decided by a readout** (the trivial one). -/
theorem readoutDecides_settling (hc : HighwayConjecture) : ReadoutDecides HasHighway :=
  readoutDecides_const _ True fun s => by simp [hc s]

/-- **A readout barrier for settling would disprove the highway conjecture.** -/
theorem not_conjecture_of_settling_barrier (h : ¬ ReadoutDecides HasHighway) :
    ¬ HighwayConjecture :=
  fun hc => h (readoutDecides_settling hc)

/-! ## The boundary -/

/-- **Under the conjecture, settling encodes no question with a "no" answer**: every encoded ant
settles, so the encoded question would be "yes" everywhere. -/
theorem no_encoding_two_answers (hc : HighwayConjecture) {α : Type*} {Q : α → Prop}
    (hQ : ∃ a, ¬ Q a) (e : α → State) : ¬ ∀ a, Q a ↔ HasHighway (e a) := by
  intro he
  obtain ⟨a, ha⟩ := hQ
  exact ha ((he a).2 (hc (e a)))

/-- An encoding of formulas into ants **works for the axiom `ax`** if a formula follows from `ax`
exactly when the ant started from its encoding settles. -/
def AxiomEncodingWorks (ax : Form) (e : Form → State) : Prop :=
  ∀ F, Ulrich.Derivable ax F ↔ HasHighway (e F)

/-- **If the highway conjecture is true, no encoding works for u4**: it would make `p → p`
follow from u4. -/
theorem no_u4_encoding_of_conjecture (hc : HighwayConjecture) (e : Form → State) :
    ¬ AxiomEncodingWorks Ulrich.u4 e :=
  no_encoding_two_answers hc ⟨_, Ulrich.not_derivable_id (.var 0)⟩ e

/-- **A working encoding for u4 would disprove the highway conjecture.** -/
theorem u4_encoding_refutes_conjecture (e : Form → State) (he : AxiomEncodingWorks Ulrich.u4 e) :
    ¬ HighwayConjecture :=
  fun hc => no_u4_encoding_of_conjecture hc e he

/-- **The boundary**: what the highway conjecture implies about readouts and encodings. Settling
is decided by a finite readout, and neither halting questions nor derivability from u4 can be
encoded as settling. Each implication runs from the conjecture; none of them can establish it. -/
theorem conjecture_boundary (hc : HighwayConjecture) :
    ReadoutDecides HasHighway ∧ (∀ n e, ¬ EncodingWorks n e) ∧
      ∀ e, ¬ AxiomEncodingWorks Ulrich.u4 e :=
  ⟨readoutDecides_settling hc, fun n e => no_encoding_of_conjecture hc n e,
    fun e => no_u4_encoding_of_conjecture hc e⟩

end Ant
