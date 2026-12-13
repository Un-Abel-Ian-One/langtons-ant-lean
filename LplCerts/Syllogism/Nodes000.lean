import LplCerts.Syllogism.Data

/-! Node checks 0–9999 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem syRange0 : ∀ i, 0 ≤ i → i < 500 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 0 500 = true)

theorem syRange1 : ∀ i, 500 ≤ i → i < 1000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 500 500 = true)

theorem syRange2 : ∀ i, 1000 ≤ i → i < 1500 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 1000 500 = true)

theorem syRange3 : ∀ i, 1500 ≤ i → i < 2000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 1500 500 = true)

theorem syRange4 : ∀ i, 2000 ≤ i → i < 2500 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 2000 500 = true)

theorem syRange5 : ∀ i, 2500 ≤ i → i < 3000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 2500 500 = true)

theorem syRange6 : ∀ i, 3000 ≤ i → i < 3500 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 3000 500 = true)

theorem syRange7 : ∀ i, 3500 ≤ i → i < 4000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 3500 500 = true)

theorem syRange8 : ∀ i, 4000 ≤ i → i < 4500 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 4000 500 = true)

theorem syRange9 : ∀ i, 4500 ≤ i → i < 5000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 4500 500 = true)

theorem syRange10 : ∀ i, 5000 ≤ i → i < 5500 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 5000 500 = true)

theorem syRange11 : ∀ i, 5500 ≤ i → i < 6000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 5500 500 = true)

theorem syRange12 : ∀ i, 6000 ≤ i → i < 6500 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 6000 500 = true)

theorem syRange13 : ∀ i, 6500 ≤ i → i < 7000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 6500 500 = true)

theorem syRange14 : ∀ i, 7000 ≤ i → i < 7500 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 7000 500 = true)

theorem syRange15 : ∀ i, 7500 ≤ i → i < 8000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 7500 500 = true)

theorem syRange16 : ∀ i, 8000 ≤ i → i < 8500 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 8000 500 = true)

theorem syRange17 : ∀ i, 8500 ≤ i → i < 9000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 8500 500 = true)

theorem syRange18 : ∀ i, 9000 ≤ i → i < 9500 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 9000 500 = true)

theorem syRange19 : ∀ i, 9500 ≤ i → i < 10000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 9500 500 = true)

theorem sySpan0 : ∀ i, 0 ≤ i → i < 10000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i := by
  intro i h1 h2
  by_cases h500 : i < 500
  · exact syRange0 i (by omega) h500
  by_cases h1000 : i < 1000
  · exact syRange1 i (by omega) h1000
  by_cases h1500 : i < 1500
  · exact syRange2 i (by omega) h1500
  by_cases h2000 : i < 2000
  · exact syRange3 i (by omega) h2000
  by_cases h2500 : i < 2500
  · exact syRange4 i (by omega) h2500
  by_cases h3000 : i < 3000
  · exact syRange5 i (by omega) h3000
  by_cases h3500 : i < 3500
  · exact syRange6 i (by omega) h3500
  by_cases h4000 : i < 4000
  · exact syRange7 i (by omega) h4000
  by_cases h4500 : i < 4500
  · exact syRange8 i (by omega) h4500
  by_cases h5000 : i < 5000
  · exact syRange9 i (by omega) h5000
  by_cases h5500 : i < 5500
  · exact syRange10 i (by omega) h5500
  by_cases h6000 : i < 6000
  · exact syRange11 i (by omega) h6000
  by_cases h6500 : i < 6500
  · exact syRange12 i (by omega) h6500
  by_cases h7000 : i < 7000
  · exact syRange13 i (by omega) h7000
  by_cases h7500 : i < 7500
  · exact syRange14 i (by omega) h7500
  by_cases h8000 : i < 8000
  · exact syRange15 i (by omega) h8000
  by_cases h8500 : i < 8500
  · exact syRange16 i (by omega) h8500
  by_cases h9000 : i < 9000
  · exact syRange17 i (by omega) h9000
  by_cases h9500 : i < 9500
  · exact syRange18 i (by omega) h9500
  exact syRange19 i (by omega) (by omega)

end Ant
