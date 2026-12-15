import LplCerts.ImpCases.Data

/-! Node checks 390792–394291 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1085 : ∀ i, 390792 ≤ i → i < 391292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 390792 500 = true)

theorem icsRange1086 : ∀ i, 391292 ≤ i → i < 391792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 391292 500 = true)

theorem icsRange1087 : ∀ i, 391792 ≤ i → i < 392292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 391792 500 = true)

theorem icsRange1088 : ∀ i, 392292 ≤ i → i < 392792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 392292 500 = true)

theorem icsRange1089 : ∀ i, 392792 ≤ i → i < 393292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 392792 500 = true)

theorem icsRange1090 : ∀ i, 393292 ≤ i → i < 393792 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 393292 500 = true)

theorem icsRange1091 : ∀ i, 393792 ≤ i → i < 394292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 393792 500 = true)

theorem icsSpan165 : ∀ i, 390792 ≤ i → i < 394292 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h391292 : i < 391292
  · exact icsRange1085 i (by omega) h391292
  by_cases h391792 : i < 391792
  · exact icsRange1086 i (by omega) h391792
  by_cases h392292 : i < 392292
  · exact icsRange1087 i (by omega) h392292
  by_cases h392792 : i < 392792
  · exact icsRange1088 i (by omega) h392792
  by_cases h393292 : i < 393292
  · exact icsRange1089 i (by omega) h393292
  by_cases h393792 : i < 393792
  · exact icsRange1090 i (by omega) h393792
  exact icsRange1091 i (by omega) (by omega)

end Ant
