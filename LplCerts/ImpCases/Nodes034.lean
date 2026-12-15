import LplCerts.ImpCases.Data

/-! Node checks 20239–21538 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange170 : ∀ i, 20239 ≤ i → i < 20637 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 20239 398 = true)

theorem icsRange171 : ∀ i, 20637 ≤ i → i < 20820 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 20637 183 = true)

theorem icsRange172 : ∀ i, 20820 ≤ i → i < 20961 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 20820 141 = true)

theorem icsRange173 : ∀ i, 20961 ≤ i → i < 21391 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 20961 430 = true)

theorem icsRange174 : ∀ i, 21391 ≤ i → i < 21539 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 21391 148 = true)

theorem icsSpan34 : ∀ i, 20239 ≤ i → i < 21539 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h20637 : i < 20637
  · exact icsRange170 i (by omega) h20637
  by_cases h20820 : i < 20820
  · exact icsRange171 i (by omega) h20820
  by_cases h20961 : i < 20961
  · exact icsRange172 i (by omega) h20961
  by_cases h21391 : i < 21391
  · exact icsRange173 i (by omega) h21391
  exact icsRange174 i (by omega) (by omega)

end Ant
