import LplCerts.PeirceChain.Data

/-! Node checks 284859–288358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange680 : ∀ i, 284859 ≤ i → i < 285359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 284859 500 = true)

theorem pchRange681 : ∀ i, 285359 ≤ i → i < 285859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 285359 500 = true)

theorem pchRange682 : ∀ i, 285859 ≤ i → i < 286359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 285859 500 = true)

theorem pchRange683 : ∀ i, 286359 ≤ i → i < 286859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 286359 500 = true)

theorem pchRange684 : ∀ i, 286859 ≤ i → i < 287359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 286859 500 = true)

theorem pchRange685 : ∀ i, 287359 ≤ i → i < 287859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 287359 500 = true)

theorem pchRange686 : ∀ i, 287859 ≤ i → i < 288359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 287859 500 = true)

theorem pchSpan94 : ∀ i, 284859 ≤ i → i < 288359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h285359 : i < 285359
  · exact pchRange680 i (by omega) h285359
  by_cases h285859 : i < 285859
  · exact pchRange681 i (by omega) h285859
  by_cases h286359 : i < 286359
  · exact pchRange682 i (by omega) h286359
  by_cases h286859 : i < 286859
  · exact pchRange683 i (by omega) h286859
  by_cases h287359 : i < 287359
  · exact pchRange684 i (by omega) h287359
  by_cases h287859 : i < 287859
  · exact pchRange685 i (by omega) h287859
  exact pchRange686 i (by omega) (by omega)

end Ant
