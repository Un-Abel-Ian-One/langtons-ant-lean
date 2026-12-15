import LplCerts.PeirceChain.Data

/-! Node checks 20264–21920 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange106 : ∀ i, 20264 ≤ i → i < 20711 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 20264 447 = true)

theorem pchRange107 : ∀ i, 20711 ≤ i → i < 21134 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 20711 423 = true)

theorem pchRange108 : ∀ i, 21134 ≤ i → i < 21521 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 21134 387 = true)

theorem pchRange109 : ∀ i, 21521 ≤ i → i < 21758 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 21521 237 = true)

theorem pchRange110 : ∀ i, 21758 ≤ i → i < 21921 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 21758 163 = true)

theorem pchSpan21 : ∀ i, 20264 ≤ i → i < 21921 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h20711 : i < 20711
  · exact pchRange106 i (by omega) h20711
  by_cases h21134 : i < 21134
  · exact pchRange107 i (by omega) h21134
  by_cases h21521 : i < 21521
  · exact pchRange108 i (by omega) h21521
  by_cases h21758 : i < 21758
  · exact pchRange109 i (by omega) h21758
  exact pchRange110 i (by omega) (by omega)

end Ant
