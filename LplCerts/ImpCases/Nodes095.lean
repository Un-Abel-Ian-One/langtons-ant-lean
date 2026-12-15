import LplCerts.ImpCases.Data

/-! Node checks 147267–150266 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange541 : ∀ i, 147267 ≤ i → i < 147767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 147267 500 = true)

theorem icsRange542 : ∀ i, 147767 ≤ i → i < 148267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 147767 500 = true)

theorem icsRange543 : ∀ i, 148267 ≤ i → i < 148767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 148267 500 = true)

theorem icsRange544 : ∀ i, 148767 ≤ i → i < 149267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 148767 500 = true)

theorem icsRange545 : ∀ i, 149267 ≤ i → i < 149767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 149267 500 = true)

theorem icsRange546 : ∀ i, 149767 ≤ i → i < 150267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 149767 500 = true)

theorem icsSpan95 : ∀ i, 147267 ≤ i → i < 150267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h147767 : i < 147767
  · exact icsRange541 i (by omega) h147767
  by_cases h148267 : i < 148267
  · exact icsRange542 i (by omega) h148267
  by_cases h148767 : i < 148767
  · exact icsRange543 i (by omega) h148767
  by_cases h149267 : i < 149267
  · exact icsRange544 i (by omega) h149267
  by_cases h149767 : i < 149767
  · exact icsRange545 i (by omega) h149767
  exact icsRange546 i (by omega) (by omega)

end Ant
