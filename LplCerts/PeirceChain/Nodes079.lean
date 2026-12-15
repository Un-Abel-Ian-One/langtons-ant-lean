import LplCerts.PeirceChain.Data

/-! Node checks 220359–225358 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange551 : ∀ i, 220359 ≤ i → i < 220859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 220359 500 = true)

theorem pchRange552 : ∀ i, 220859 ≤ i → i < 221359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 220859 500 = true)

theorem pchRange553 : ∀ i, 221359 ≤ i → i < 221859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 221359 500 = true)

theorem pchRange554 : ∀ i, 221859 ≤ i → i < 222359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 221859 500 = true)

theorem pchRange555 : ∀ i, 222359 ≤ i → i < 222859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 222359 500 = true)

theorem pchRange556 : ∀ i, 222859 ≤ i → i < 223359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 222859 500 = true)

theorem pchRange557 : ∀ i, 223359 ≤ i → i < 223859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 223359 500 = true)

theorem pchRange558 : ∀ i, 223859 ≤ i → i < 224359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 223859 500 = true)

theorem pchRange559 : ∀ i, 224359 ≤ i → i < 224859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 224359 500 = true)

theorem pchRange560 : ∀ i, 224859 ≤ i → i < 225359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 224859 500 = true)

theorem pchSpan79 : ∀ i, 220359 ≤ i → i < 225359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h220859 : i < 220859
  · exact pchRange551 i (by omega) h220859
  by_cases h221359 : i < 221359
  · exact pchRange552 i (by omega) h221359
  by_cases h221859 : i < 221859
  · exact pchRange553 i (by omega) h221859
  by_cases h222359 : i < 222359
  · exact pchRange554 i (by omega) h222359
  by_cases h222859 : i < 222859
  · exact pchRange555 i (by omega) h222859
  by_cases h223359 : i < 223359
  · exact pchRange556 i (by omega) h223359
  by_cases h223859 : i < 223859
  · exact pchRange557 i (by omega) h223859
  by_cases h224359 : i < 224359
  · exact pchRange558 i (by omega) h224359
  by_cases h224859 : i < 224859
  · exact pchRange559 i (by omega) h224859
  exact pchRange560 i (by omega) (by omega)

end Ant
