import LplCerts.PeirceChain.Data

/-! Node checks 126017–128816 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange359 : ∀ i, 126017 ≤ i → i < 126517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 126017 500 = true)

theorem pchRange360 : ∀ i, 126517 ≤ i → i < 127017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 126517 500 = true)

theorem pchRange361 : ∀ i, 127017 ≤ i → i < 127517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 127017 500 = true)

theorem pchRange362 : ∀ i, 127517 ≤ i → i < 128017 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 127517 500 = true)

theorem pchRange363 : ∀ i, 128017 ≤ i → i < 128517 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 128017 500 = true)

theorem pchRange364 : ∀ i, 128517 ≤ i → i < 128817 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 128517 300 = true)

theorem pchSpan58 : ∀ i, 126017 ≤ i → i < 128817 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h126517 : i < 126517
  · exact pchRange359 i (by omega) h126517
  by_cases h127017 : i < 127017
  · exact pchRange360 i (by omega) h127017
  by_cases h127517 : i < 127517
  · exact pchRange361 i (by omega) h127517
  by_cases h128017 : i < 128017
  · exact pchRange362 i (by omega) h128017
  by_cases h128517 : i < 128517
  · exact pchRange363 i (by omega) h128517
  exact pchRange364 i (by omega) (by omega)

end Ant
