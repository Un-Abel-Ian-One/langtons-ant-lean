import LplCerts.ImpCases.Data

/-! Node checks 894260–897759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2110 : ∀ i, 894260 ≤ i → i < 894760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 894260 500 = true)

theorem icsRange2111 : ∀ i, 894760 ≤ i → i < 895260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 894760 500 = true)

theorem icsRange2112 : ∀ i, 895260 ≤ i → i < 895760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 895260 500 = true)

theorem icsRange2113 : ∀ i, 895760 ≤ i → i < 896260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 895760 500 = true)

theorem icsRange2114 : ∀ i, 896260 ≤ i → i < 896760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 896260 500 = true)

theorem icsRange2115 : ∀ i, 896760 ≤ i → i < 897260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 896760 500 = true)

theorem icsRange2116 : ∀ i, 897260 ≤ i → i < 897760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 897260 500 = true)

theorem icsSpan287 : ∀ i, 894260 ≤ i → i < 897760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h894760 : i < 894760
  · exact icsRange2110 i (by omega) h894760
  by_cases h895260 : i < 895260
  · exact icsRange2111 i (by omega) h895260
  by_cases h895760 : i < 895760
  · exact icsRange2112 i (by omega) h895760
  by_cases h896260 : i < 896260
  · exact icsRange2113 i (by omega) h896260
  by_cases h896760 : i < 896760
  · exact icsRange2114 i (by omega) h896760
  by_cases h897260 : i < 897260
  · exact icsRange2115 i (by omega) h897260
  exact icsRange2116 i (by omega) (by omega)

end Ant
