import LplCerts.ImpCases.Data

/-! Node checks 17794–20238 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange165 : ∀ i, 17794 ≤ i → i < 18294 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 17794 500 = true)

theorem icsRange166 : ∀ i, 18294 ≤ i → i < 18794 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 18294 500 = true)

theorem icsRange167 : ∀ i, 18794 ≤ i → i < 19239 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 18794 445 = true)

theorem icsRange168 : ∀ i, 19239 ≤ i → i < 19739 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 19239 500 = true)

theorem icsRange169 : ∀ i, 19739 ≤ i → i < 20239 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 19739 500 = true)

theorem icsSpan33 : ∀ i, 17794 ≤ i → i < 20239 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h18294 : i < 18294
  · exact icsRange165 i (by omega) h18294
  by_cases h18794 : i < 18794
  · exact icsRange166 i (by omega) h18794
  by_cases h19239 : i < 19239
  · exact icsRange167 i (by omega) h19239
  by_cases h19739 : i < 19739
  · exact icsRange168 i (by omega) h19739
  exact icsRange169 i (by omega) (by omega)

end Ant
