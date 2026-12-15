import LplCerts.PeirceChain.Data

/-! Node checks 48504–50219 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange187 : ∀ i, 48504 ≤ i → i < 49004 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 48504 500 = true)

theorem pchRange188 : ∀ i, 49004 ≤ i → i < 49226 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 49004 222 = true)

theorem pchRange189 : ∀ i, 49226 ≤ i → i < 49721 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 49226 495 = true)

theorem pchRange190 : ∀ i, 49721 ≤ i → i < 49986 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 49721 265 = true)

theorem pchRange191 : ∀ i, 49986 ≤ i → i < 50220 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 49986 234 = true)

theorem pchSpan35 : ∀ i, 48504 ≤ i → i < 50220 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h49004 : i < 49004
  · exact pchRange187 i (by omega) h49004
  by_cases h49226 : i < 49226
  · exact pchRange188 i (by omega) h49226
  by_cases h49721 : i < 49721
  · exact pchRange189 i (by omega) h49721
  by_cases h49986 : i < 49986
  · exact pchRange190 i (by omega) h49986
  exact pchRange191 i (by omega) (by omega)

end Ant
