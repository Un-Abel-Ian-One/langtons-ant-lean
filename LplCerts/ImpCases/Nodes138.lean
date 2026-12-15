import LplCerts.ImpCases.Data

/-! Node checks 290254–293740 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange866 : ∀ i, 290254 ≤ i → i < 290754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 290254 500 = true)

theorem icsRange867 : ∀ i, 290754 ≤ i → i < 291254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 290754 500 = true)

theorem icsRange868 : ∀ i, 291254 ≤ i → i < 291754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 291254 500 = true)

theorem icsRange869 : ∀ i, 291754 ≤ i → i < 292254 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 291754 500 = true)

theorem icsRange870 : ∀ i, 292254 ≤ i → i < 292754 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 292254 500 = true)

theorem icsRange871 : ∀ i, 292754 ≤ i → i < 293241 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 292754 487 = true)

theorem icsRange872 : ∀ i, 293241 ≤ i → i < 293741 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 293241 500 = true)

theorem icsSpan138 : ∀ i, 290254 ≤ i → i < 293741 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h290754 : i < 290754
  · exact icsRange866 i (by omega) h290754
  by_cases h291254 : i < 291254
  · exact icsRange867 i (by omega) h291254
  by_cases h291754 : i < 291754
  · exact icsRange868 i (by omega) h291754
  by_cases h292254 : i < 292254
  · exact icsRange869 i (by omega) h292254
  by_cases h292754 : i < 292754
  · exact icsRange870 i (by omega) h292754
  by_cases h293241 : i < 293241
  · exact icsRange871 i (by omega) h293241
  exact icsRange872 i (by omega) (by omega)

end Ant
