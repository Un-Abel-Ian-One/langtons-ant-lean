import LplCerts.ImpCases.Data

/-! Node checks 221012–222311 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange712 : ∀ i, 221012 ≤ i → i < 221512 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 221012 500 = true)

theorem icsRange713 : ∀ i, 221512 ≤ i → i < 221946 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 221512 434 = true)

theorem icsRange714 : ∀ i, 221946 ≤ i → i < 222058 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 221946 112 = true)

theorem icsRange715 : ∀ i, 222058 ≤ i → i < 222289 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 222058 231 = true)

theorem icsRange716 : ∀ i, 222289 ≤ i → i < 222312 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 222289 23 = true)

theorem icsSpan118 : ∀ i, 221012 ≤ i → i < 222312 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h221512 : i < 221512
  · exact icsRange712 i (by omega) h221512
  by_cases h221946 : i < 221946
  · exact icsRange713 i (by omega) h221946
  by_cases h222058 : i < 222058
  · exact icsRange714 i (by omega) h222058
  by_cases h222289 : i < 222289
  · exact icsRange715 i (by omega) h222289
  exact icsRange716 i (by omega) (by omega)

end Ant
