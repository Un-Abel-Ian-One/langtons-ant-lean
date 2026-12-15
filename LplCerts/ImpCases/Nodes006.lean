import LplCerts.ImpCases.Data

/-! Node checks 1117–1303 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange30 : ∀ i, 1117 ≤ i → i < 1150 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1117 33 = true)

theorem icsRange31 : ∀ i, 1150 ≤ i → i < 1187 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1150 37 = true)

theorem icsRange32 : ∀ i, 1187 ≤ i → i < 1234 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1187 47 = true)

theorem icsRange33 : ∀ i, 1234 ≤ i → i < 1282 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1234 48 = true)

theorem icsRange34 : ∀ i, 1282 ≤ i → i < 1304 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1282 22 = true)

theorem icsSpan6 : ∀ i, 1117 ≤ i → i < 1304 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h1150 : i < 1150
  · exact icsRange30 i (by omega) h1150
  by_cases h1187 : i < 1187
  · exact icsRange31 i (by omega) h1187
  by_cases h1234 : i < 1234
  · exact icsRange32 i (by omega) h1234
  by_cases h1282 : i < 1282
  · exact icsRange33 i (by omega) h1282
  exact icsRange34 i (by omega) (by omega)

end Ant
