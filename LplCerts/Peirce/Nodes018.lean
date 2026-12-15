import LplCerts.Peirce.Data

/-! Node checks 31272–34771 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange97 : ∀ i, 31272 ≤ i → i < 31772 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 31272 500 = true)

theorem pcRange98 : ∀ i, 31772 ≤ i → i < 32272 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 31772 500 = true)

theorem pcRange99 : ∀ i, 32272 ≤ i → i < 32772 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 32272 500 = true)

theorem pcRange100 : ∀ i, 32772 ≤ i → i < 33272 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 32772 500 = true)

theorem pcRange101 : ∀ i, 33272 ≤ i → i < 33772 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 33272 500 = true)

theorem pcRange102 : ∀ i, 33772 ≤ i → i < 34272 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 33772 500 = true)

theorem pcRange103 : ∀ i, 34272 ≤ i → i < 34772 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 34272 500 = true)

theorem pcSpan18 : ∀ i, 31272 ≤ i → i < 34772 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h31772 : i < 31772
  · exact pcRange97 i (by omega) h31772
  by_cases h32272 : i < 32272
  · exact pcRange98 i (by omega) h32272
  by_cases h32772 : i < 32772
  · exact pcRange99 i (by omega) h32772
  by_cases h33272 : i < 33272
  · exact pcRange100 i (by omega) h33272
  by_cases h33772 : i < 33772
  · exact pcRange101 i (by omega) h33772
  by_cases h34272 : i < 34272
  · exact pcRange102 i (by omega) h34272
  exact pcRange103 i (by omega) (by omega)

end Ant
