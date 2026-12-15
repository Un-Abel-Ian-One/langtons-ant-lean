import LplCerts.ImpCases.Data

/-! Node checks 4110–4237 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange70 : ∀ i, 4110 ≤ i → i < 4150 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 4110 40 = true)

theorem icsRange71 : ∀ i, 4150 ≤ i → i < 4165 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 4150 15 = true)

theorem icsRange72 : ∀ i, 4165 ≤ i → i < 4185 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 4165 20 = true)

theorem icsRange73 : ∀ i, 4185 ≤ i → i < 4216 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 4185 31 = true)

theorem icsRange74 : ∀ i, 4216 ≤ i → i < 4238 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 4216 22 = true)

theorem icsSpan14 : ∀ i, 4110 ≤ i → i < 4238 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h4150 : i < 4150
  · exact icsRange70 i (by omega) h4150
  by_cases h4165 : i < 4165
  · exact icsRange71 i (by omega) h4165
  by_cases h4185 : i < 4185
  · exact icsRange72 i (by omega) h4185
  by_cases h4216 : i < 4216
  · exact icsRange73 i (by omega) h4216
  exact icsRange74 i (by omega) (by omega)

end Ant
