import LplCerts.PeirceChain.Data

/-! Node checks 133269–139268 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange374 : ∀ i, 133269 ≤ i → i < 133769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 133269 500 = true)

theorem pchRange375 : ∀ i, 133769 ≤ i → i < 134269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 133769 500 = true)

theorem pchRange376 : ∀ i, 134269 ≤ i → i < 134769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 134269 500 = true)

theorem pchRange377 : ∀ i, 134769 ≤ i → i < 135269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 134769 500 = true)

theorem pchRange378 : ∀ i, 135269 ≤ i → i < 135769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 135269 500 = true)

theorem pchRange379 : ∀ i, 135769 ≤ i → i < 136269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 135769 500 = true)

theorem pchRange380 : ∀ i, 136269 ≤ i → i < 136769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 136269 500 = true)

theorem pchRange381 : ∀ i, 136769 ≤ i → i < 137269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 136769 500 = true)

theorem pchRange382 : ∀ i, 137269 ≤ i → i < 137769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 137269 500 = true)

theorem pchRange383 : ∀ i, 137769 ≤ i → i < 138269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 137769 500 = true)

theorem pchRange384 : ∀ i, 138269 ≤ i → i < 138769 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 138269 500 = true)

theorem pchRange385 : ∀ i, 138769 ≤ i → i < 139269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 138769 500 = true)

theorem pchSpan60 : ∀ i, 133269 ≤ i → i < 139269 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h133769 : i < 133769
  · exact pchRange374 i (by omega) h133769
  by_cases h134269 : i < 134269
  · exact pchRange375 i (by omega) h134269
  by_cases h134769 : i < 134769
  · exact pchRange376 i (by omega) h134769
  by_cases h135269 : i < 135269
  · exact pchRange377 i (by omega) h135269
  by_cases h135769 : i < 135769
  · exact pchRange378 i (by omega) h135769
  by_cases h136269 : i < 136269
  · exact pchRange379 i (by omega) h136269
  by_cases h136769 : i < 136769
  · exact pchRange380 i (by omega) h136769
  by_cases h137269 : i < 137269
  · exact pchRange381 i (by omega) h137269
  by_cases h137769 : i < 137769
  · exact pchRange382 i (by omega) h137769
  by_cases h138269 : i < 138269
  · exact pchRange383 i (by omega) h138269
  by_cases h138769 : i < 138769
  · exact pchRange384 i (by omega) h138769
  exact pchRange385 i (by omega) (by omega)

end Ant
