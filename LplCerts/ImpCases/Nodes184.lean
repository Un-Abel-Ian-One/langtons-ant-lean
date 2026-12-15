import LplCerts.ImpCases.Data

/-! Node checks 469408–473907 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1247 : ∀ i, 469408 ≤ i → i < 469908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 469408 500 = true)

theorem icsRange1248 : ∀ i, 469908 ≤ i → i < 470408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 469908 500 = true)

theorem icsRange1249 : ∀ i, 470408 ≤ i → i < 470908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 470408 500 = true)

theorem icsRange1250 : ∀ i, 470908 ≤ i → i < 471408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 470908 500 = true)

theorem icsRange1251 : ∀ i, 471408 ≤ i → i < 471908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 471408 500 = true)

theorem icsRange1252 : ∀ i, 471908 ≤ i → i < 472408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 471908 500 = true)

theorem icsRange1253 : ∀ i, 472408 ≤ i → i < 472908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 472408 500 = true)

theorem icsRange1254 : ∀ i, 472908 ≤ i → i < 473408 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 472908 500 = true)

theorem icsRange1255 : ∀ i, 473408 ≤ i → i < 473908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 473408 500 = true)

theorem icsSpan184 : ∀ i, 469408 ≤ i → i < 473908 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h469908 : i < 469908
  · exact icsRange1247 i (by omega) h469908
  by_cases h470408 : i < 470408
  · exact icsRange1248 i (by omega) h470408
  by_cases h470908 : i < 470908
  · exact icsRange1249 i (by omega) h470908
  by_cases h471408 : i < 471408
  · exact icsRange1250 i (by omega) h471408
  by_cases h471908 : i < 471908
  · exact icsRange1251 i (by omega) h471908
  by_cases h472408 : i < 472408
  · exact icsRange1252 i (by omega) h472408
  by_cases h472908 : i < 472908
  · exact icsRange1253 i (by omega) h472908
  by_cases h473408 : i < 473408
  · exact icsRange1254 i (by omega) h473408
  exact icsRange1255 i (by omega) (by omega)

end Ant
