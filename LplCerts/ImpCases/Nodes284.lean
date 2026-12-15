import LplCerts.ImpCases.Data

/-! Node checks 883760–887259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2089 : ∀ i, 883760 ≤ i → i < 884260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 883760 500 = true)

theorem icsRange2090 : ∀ i, 884260 ≤ i → i < 884760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 884260 500 = true)

theorem icsRange2091 : ∀ i, 884760 ≤ i → i < 885260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 884760 500 = true)

theorem icsRange2092 : ∀ i, 885260 ≤ i → i < 885760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 885260 500 = true)

theorem icsRange2093 : ∀ i, 885760 ≤ i → i < 886260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 885760 500 = true)

theorem icsRange2094 : ∀ i, 886260 ≤ i → i < 886760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 886260 500 = true)

theorem icsRange2095 : ∀ i, 886760 ≤ i → i < 887260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 886760 500 = true)

theorem icsSpan284 : ∀ i, 883760 ≤ i → i < 887260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h884260 : i < 884260
  · exact icsRange2089 i (by omega) h884260
  by_cases h884760 : i < 884760
  · exact icsRange2090 i (by omega) h884760
  by_cases h885260 : i < 885260
  · exact icsRange2091 i (by omega) h885260
  by_cases h885760 : i < 885760
  · exact icsRange2092 i (by omega) h885760
  by_cases h886260 : i < 886260
  · exact icsRange2093 i (by omega) h886260
  by_cases h886760 : i < 886760
  · exact icsRange2094 i (by omega) h886760
  exact icsRange2095 i (by omega) (by omega)

end Ant
