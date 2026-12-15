import LplCerts.ImpCases.Data

/-! Node checks 783–1116 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange25 : ∀ i, 783 ≤ i → i < 807 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 783 24 = true)

theorem icsRange26 : ∀ i, 807 ≤ i → i < 951 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 807 144 = true)

theorem icsRange27 : ∀ i, 951 ≤ i → i < 1009 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 951 58 = true)

theorem icsRange28 : ∀ i, 1009 ≤ i → i < 1063 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1009 54 = true)

theorem icsRange29 : ∀ i, 1063 ≤ i → i < 1117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1063 54 = true)

theorem icsSpan5 : ∀ i, 783 ≤ i → i < 1117 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h807 : i < 807
  · exact icsRange25 i (by omega) h807
  by_cases h951 : i < 951
  · exact icsRange26 i (by omega) h951
  by_cases h1009 : i < 1009
  · exact icsRange27 i (by omega) h1009
  by_cases h1063 : i < 1063
  · exact icsRange28 i (by omega) h1063
  exact icsRange29 i (by omega) (by omega)

end Ant
