import LplCerts.PeirceChain.Data

/-! Node checks 141969–146833 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange392 : ∀ i, 141969 ≤ i → i < 142335 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 141969 366 = true)

theorem pchRange393 : ∀ i, 142335 ≤ i → i < 142835 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 142335 500 = true)

theorem pchRange394 : ∀ i, 142835 ≤ i → i < 143335 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 142835 500 = true)

theorem pchRange395 : ∀ i, 143335 ≤ i → i < 143835 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 143335 500 = true)

theorem pchRange396 : ∀ i, 143835 ≤ i → i < 144335 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 143835 500 = true)

theorem pchRange397 : ∀ i, 144335 ≤ i → i < 144835 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 144335 500 = true)

theorem pchRange398 : ∀ i, 144835 ≤ i → i < 145334 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 144835 499 = true)

theorem pchRange399 : ∀ i, 145334 ≤ i → i < 145834 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 145334 500 = true)

theorem pchRange400 : ∀ i, 145834 ≤ i → i < 146334 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 145834 500 = true)

theorem pchRange401 : ∀ i, 146334 ≤ i → i < 146834 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 146334 500 = true)

theorem pchSpan62 : ∀ i, 141969 ≤ i → i < 146834 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h142335 : i < 142335
  · exact pchRange392 i (by omega) h142335
  by_cases h142835 : i < 142835
  · exact pchRange393 i (by omega) h142835
  by_cases h143335 : i < 143335
  · exact pchRange394 i (by omega) h143335
  by_cases h143835 : i < 143835
  · exact pchRange395 i (by omega) h143835
  by_cases h144335 : i < 144335
  · exact pchRange396 i (by omega) h144335
  by_cases h144835 : i < 144835
  · exact pchRange397 i (by omega) h144835
  by_cases h145334 : i < 145334
  · exact pchRange398 i (by omega) h145334
  by_cases h145834 : i < 145834
  · exact pchRange399 i (by omega) h145834
  by_cases h146334 : i < 146334
  · exact pchRange400 i (by omega) h146334
  exact pchRange401 i (by omega) (by omega)

end Ant
