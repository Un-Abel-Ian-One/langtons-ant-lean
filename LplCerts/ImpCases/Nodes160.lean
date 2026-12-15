import LplCerts.ImpCases.Data

/-! Node checks 368875–375374 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1039 : ∀ i, 368875 ≤ i → i < 369375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 368875 500 = true)

theorem icsRange1040 : ∀ i, 369375 ≤ i → i < 369875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 369375 500 = true)

theorem icsRange1041 : ∀ i, 369875 ≤ i → i < 370375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 369875 500 = true)

theorem icsRange1042 : ∀ i, 370375 ≤ i → i < 370875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 370375 500 = true)

theorem icsRange1043 : ∀ i, 370875 ≤ i → i < 371375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 370875 500 = true)

theorem icsRange1044 : ∀ i, 371375 ≤ i → i < 371875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 371375 500 = true)

theorem icsRange1045 : ∀ i, 371875 ≤ i → i < 372375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 371875 500 = true)

theorem icsRange1046 : ∀ i, 372375 ≤ i → i < 372875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 372375 500 = true)

theorem icsRange1047 : ∀ i, 372875 ≤ i → i < 373375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 372875 500 = true)

theorem icsRange1048 : ∀ i, 373375 ≤ i → i < 373875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 373375 500 = true)

theorem icsRange1049 : ∀ i, 373875 ≤ i → i < 374375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 373875 500 = true)

theorem icsRange1050 : ∀ i, 374375 ≤ i → i < 374875 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 374375 500 = true)

theorem icsRange1051 : ∀ i, 374875 ≤ i → i < 375375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 374875 500 = true)

theorem icsSpan160 : ∀ i, 368875 ≤ i → i < 375375 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h369375 : i < 369375
  · exact icsRange1039 i (by omega) h369375
  by_cases h369875 : i < 369875
  · exact icsRange1040 i (by omega) h369875
  by_cases h370375 : i < 370375
  · exact icsRange1041 i (by omega) h370375
  by_cases h370875 : i < 370875
  · exact icsRange1042 i (by omega) h370875
  by_cases h371375 : i < 371375
  · exact icsRange1043 i (by omega) h371375
  by_cases h371875 : i < 371875
  · exact icsRange1044 i (by omega) h371875
  by_cases h372375 : i < 372375
  · exact icsRange1045 i (by omega) h372375
  by_cases h372875 : i < 372875
  · exact icsRange1046 i (by omega) h372875
  by_cases h373375 : i < 373375
  · exact icsRange1047 i (by omega) h373375
  by_cases h373875 : i < 373875
  · exact icsRange1048 i (by omega) h373875
  by_cases h374375 : i < 374375
  · exact icsRange1049 i (by omega) h374375
  by_cases h374875 : i < 374875
  · exact icsRange1050 i (by omega) h374875
  exact icsRange1051 i (by omega) (by omega)

end Ant
