import LplCerts.PeirceChain.Data

/-! Node checks 18276–20263 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange101 : ∀ i, 18276 ≤ i → i < 18342 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 18276 66 = true)

theorem pchRange102 : ∀ i, 18342 ≤ i → i < 18764 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 18342 422 = true)

theorem pchRange103 : ∀ i, 18764 ≤ i → i < 19264 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 18764 500 = true)

theorem pchRange104 : ∀ i, 19264 ≤ i → i < 19764 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 19264 500 = true)

theorem pchRange105 : ∀ i, 19764 ≤ i → i < 20264 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 19764 500 = true)

theorem pchSpan20 : ∀ i, 18276 ≤ i → i < 20264 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h18342 : i < 18342
  · exact pchRange101 i (by omega) h18342
  by_cases h18764 : i < 18764
  · exact pchRange102 i (by omega) h18764
  by_cases h19264 : i < 19264
  · exact pchRange103 i (by omega) h19264
  by_cases h19764 : i < 19764
  · exact pchRange104 i (by omega) h19764
  exact pchRange105 i (by omega) (by omega)

end Ant
