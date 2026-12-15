import LplCerts.ImpCases.Data

/-! Node checks 135449–137948 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange513 : ∀ i, 135449 ≤ i → i < 135949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 135449 500 = true)

theorem icsRange514 : ∀ i, 135949 ≤ i → i < 136449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 135949 500 = true)

theorem icsRange515 : ∀ i, 136449 ≤ i → i < 136949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 136449 500 = true)

theorem icsRange516 : ∀ i, 136949 ≤ i → i < 137449 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 136949 500 = true)

theorem icsRange517 : ∀ i, 137449 ≤ i → i < 137949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 137449 500 = true)

theorem icsSpan91 : ∀ i, 135449 ≤ i → i < 137949 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h135949 : i < 135949
  · exact icsRange513 i (by omega) h135949
  by_cases h136449 : i < 136449
  · exact icsRange514 i (by omega) h136449
  by_cases h136949 : i < 136949
  · exact icsRange515 i (by omega) h136949
  by_cases h137449 : i < 137449
  · exact icsRange516 i (by omega) h137449
  exact icsRange517 i (by omega) (by omega)

end Ant
