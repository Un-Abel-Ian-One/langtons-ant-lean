import LplCerts.PeirceChain.Data

/-! Node checks 252359–256858 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange615 : ∀ i, 252359 ≤ i → i < 252859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 252359 500 = true)

theorem pchRange616 : ∀ i, 252859 ≤ i → i < 253359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 252859 500 = true)

theorem pchRange617 : ∀ i, 253359 ≤ i → i < 253859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 253359 500 = true)

theorem pchRange618 : ∀ i, 253859 ≤ i → i < 254359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 253859 500 = true)

theorem pchRange619 : ∀ i, 254359 ≤ i → i < 254859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 254359 500 = true)

theorem pchRange620 : ∀ i, 254859 ≤ i → i < 255359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 254859 500 = true)

theorem pchRange621 : ∀ i, 255359 ≤ i → i < 255859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 255359 500 = true)

theorem pchRange622 : ∀ i, 255859 ≤ i → i < 256359 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 255859 500 = true)

theorem pchRange623 : ∀ i, 256359 ≤ i → i < 256859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 256359 500 = true)

theorem pchSpan86 : ∀ i, 252359 ≤ i → i < 256859 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h252859 : i < 252859
  · exact pchRange615 i (by omega) h252859
  by_cases h253359 : i < 253359
  · exact pchRange616 i (by omega) h253359
  by_cases h253859 : i < 253859
  · exact pchRange617 i (by omega) h253859
  by_cases h254359 : i < 254359
  · exact pchRange618 i (by omega) h254359
  by_cases h254859 : i < 254859
  · exact pchRange619 i (by omega) h254859
  by_cases h255359 : i < 255359
  · exact pchRange620 i (by omega) h255359
  by_cases h255859 : i < 255859
  · exact pchRange621 i (by omega) h255859
  by_cases h256359 : i < 256359
  · exact pchRange622 i (by omega) h256359
  exact pchRange623 i (by omega) (by omega)

end Ant
