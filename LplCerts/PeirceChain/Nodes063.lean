import LplCerts.PeirceChain.Data

/-! Node checks 146834–152333 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange402 : ∀ i, 146834 ≤ i → i < 147334 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 146834 500 = true)

theorem pchRange403 : ∀ i, 147334 ≤ i → i < 147834 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 147334 500 = true)

theorem pchRange404 : ∀ i, 147834 ≤ i → i < 148334 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 147834 500 = true)

theorem pchRange405 : ∀ i, 148334 ≤ i → i < 148834 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 148334 500 = true)

theorem pchRange406 : ∀ i, 148834 ≤ i → i < 149334 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 148834 500 = true)

theorem pchRange407 : ∀ i, 149334 ≤ i → i < 149834 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 149334 500 = true)

theorem pchRange408 : ∀ i, 149834 ≤ i → i < 150334 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 149834 500 = true)

theorem pchRange409 : ∀ i, 150334 ≤ i → i < 150834 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 150334 500 = true)

theorem pchRange410 : ∀ i, 150834 ≤ i → i < 151334 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 150834 500 = true)

theorem pchRange411 : ∀ i, 151334 ≤ i → i < 151834 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 151334 500 = true)

theorem pchRange412 : ∀ i, 151834 ≤ i → i < 152334 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 151834 500 = true)

theorem pchSpan63 : ∀ i, 146834 ≤ i → i < 152334 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h147334 : i < 147334
  · exact pchRange402 i (by omega) h147334
  by_cases h147834 : i < 147834
  · exact pchRange403 i (by omega) h147834
  by_cases h148334 : i < 148334
  · exact pchRange404 i (by omega) h148334
  by_cases h148834 : i < 148834
  · exact pchRange405 i (by omega) h148834
  by_cases h149334 : i < 149334
  · exact pchRange406 i (by omega) h149334
  by_cases h149834 : i < 149834
  · exact pchRange407 i (by omega) h149834
  by_cases h150334 : i < 150334
  · exact pchRange408 i (by omega) h150334
  by_cases h150834 : i < 150834
  · exact pchRange409 i (by omega) h150834
  by_cases h151334 : i < 151334
  · exact pchRange410 i (by omega) h151334
  by_cases h151834 : i < 151834
  · exact pchRange411 i (by omega) h151834
  exact pchRange412 i (by omega) (by omega)

end Ant
