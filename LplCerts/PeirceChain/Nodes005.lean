import LplCerts.PeirceChain.Data

/-! Node checks 1628–2235 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange25 : ∀ i, 1628 ≤ i → i < 1672 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 1628 44 = true)

theorem pchRange26 : ∀ i, 1672 ≤ i → i < 1890 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 1672 218 = true)

theorem pchRange27 : ∀ i, 1890 ≤ i → i < 2071 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 1890 181 = true)

theorem pchRange28 : ∀ i, 2071 ≤ i → i < 2186 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 2071 115 = true)

theorem pchRange29 : ∀ i, 2186 ≤ i → i < 2236 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 2186 50 = true)

theorem pchSpan5 : ∀ i, 1628 ≤ i → i < 2236 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h1672 : i < 1672
  · exact pchRange25 i (by omega) h1672
  by_cases h1890 : i < 1890
  · exact pchRange26 i (by omega) h1890
  by_cases h2071 : i < 2071
  · exact pchRange27 i (by omega) h2071
  by_cases h2186 : i < 2186
  · exact pchRange28 i (by omega) h2186
  exact pchRange29 i (by omega) (by omega)

end Ant
