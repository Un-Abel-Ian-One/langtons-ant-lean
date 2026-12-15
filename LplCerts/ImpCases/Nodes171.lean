import LplCerts.ImpCases.Data

/-! Node checks 412758–418757 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1132 : ∀ i, 412758 ≤ i → i < 413258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 412758 500 = true)

theorem icsRange1133 : ∀ i, 413258 ≤ i → i < 413758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 413258 500 = true)

theorem icsRange1134 : ∀ i, 413758 ≤ i → i < 414258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 413758 500 = true)

theorem icsRange1135 : ∀ i, 414258 ≤ i → i < 414758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 414258 500 = true)

theorem icsRange1136 : ∀ i, 414758 ≤ i → i < 415258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 414758 500 = true)

theorem icsRange1137 : ∀ i, 415258 ≤ i → i < 415758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 415258 500 = true)

theorem icsRange1138 : ∀ i, 415758 ≤ i → i < 416258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 415758 500 = true)

theorem icsRange1139 : ∀ i, 416258 ≤ i → i < 416758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 416258 500 = true)

theorem icsRange1140 : ∀ i, 416758 ≤ i → i < 417258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 416758 500 = true)

theorem icsRange1141 : ∀ i, 417258 ≤ i → i < 417758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 417258 500 = true)

theorem icsRange1142 : ∀ i, 417758 ≤ i → i < 418258 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 417758 500 = true)

theorem icsRange1143 : ∀ i, 418258 ≤ i → i < 418758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 418258 500 = true)

theorem icsSpan171 : ∀ i, 412758 ≤ i → i < 418758 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h413258 : i < 413258
  · exact icsRange1132 i (by omega) h413258
  by_cases h413758 : i < 413758
  · exact icsRange1133 i (by omega) h413758
  by_cases h414258 : i < 414258
  · exact icsRange1134 i (by omega) h414258
  by_cases h414758 : i < 414758
  · exact icsRange1135 i (by omega) h414758
  by_cases h415258 : i < 415258
  · exact icsRange1136 i (by omega) h415258
  by_cases h415758 : i < 415758
  · exact icsRange1137 i (by omega) h415758
  by_cases h416258 : i < 416258
  · exact icsRange1138 i (by omega) h416258
  by_cases h416758 : i < 416758
  · exact icsRange1139 i (by omega) h416758
  by_cases h417258 : i < 417258
  · exact icsRange1140 i (by omega) h417258
  by_cases h417758 : i < 417758
  · exact icsRange1141 i (by omega) h417758
  by_cases h418258 : i < 418258
  · exact icsRange1142 i (by omega) h418258
  exact icsRange1143 i (by omega) (by omega)

end Ant
