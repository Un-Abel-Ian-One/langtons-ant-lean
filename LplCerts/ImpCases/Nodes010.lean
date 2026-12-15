import LplCerts.ImpCases.Data

/-! Node checks 2445–2839 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange50 : ∀ i, 2445 ≤ i → i < 2534 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2445 89 = true)

theorem icsRange51 : ∀ i, 2534 ≤ i → i < 2626 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2534 92 = true)

theorem icsRange52 : ∀ i, 2626 ≤ i → i < 2697 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2626 71 = true)

theorem icsRange53 : ∀ i, 2697 ≤ i → i < 2813 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2697 116 = true)

theorem icsRange54 : ∀ i, 2813 ≤ i → i < 2840 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2813 27 = true)

theorem icsSpan10 : ∀ i, 2445 ≤ i → i < 2840 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h2534 : i < 2534
  · exact icsRange50 i (by omega) h2534
  by_cases h2626 : i < 2626
  · exact icsRange51 i (by omega) h2626
  by_cases h2697 : i < 2697
  · exact icsRange52 i (by omega) h2697
  by_cases h2813 : i < 2813
  · exact icsRange53 i (by omega) h2813
  exact icsRange54 i (by omega) (by omega)

end Ant
