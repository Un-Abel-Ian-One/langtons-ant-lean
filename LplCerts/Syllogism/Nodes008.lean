import LplCerts.Syllogism.Data

/-! Node checks 80000–82332 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem syRange160 : ∀ i, 80000 ≤ i → i < 80500 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 80000 500 = true)

theorem syRange161 : ∀ i, 80500 ≤ i → i < 81000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 80500 500 = true)

theorem syRange162 : ∀ i, 81000 ≤ i → i < 81500 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 81000 500 = true)

theorem syRange163 : ∀ i, 81500 ≤ i → i < 82000 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 81500 500 = true)

theorem syRange164 : ∀ i, 82000 ≤ i → i < 82333 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i)) 82000 333 = true)

theorem sySpan8 : ∀ i, 80000 ≤ i → i < 82333 →
    SNodeOK syLook syLen sySize syVal syMenuIdx syFind syFneg i := by
  intro i h1 h2
  by_cases h80500 : i < 80500
  · exact syRange160 i (by omega) h80500
  by_cases h81000 : i < 81000
  · exact syRange161 i (by omega) h81000
  by_cases h81500 : i < 81500
  · exact syRange162 i (by omega) h81500
  by_cases h82000 : i < 82000
  · exact syRange163 i (by omega) h82000
  exact syRange164 i (by omega) (by omega)

end Ant
