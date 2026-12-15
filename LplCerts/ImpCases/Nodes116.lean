import LplCerts.ImpCases.Data

/-! Node checks 213691–218190 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange697 : ∀ i, 213691 ≤ i → i < 214191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 213691 500 = true)

theorem icsRange698 : ∀ i, 214191 ≤ i → i < 214691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 214191 500 = true)

theorem icsRange699 : ∀ i, 214691 ≤ i → i < 215191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 214691 500 = true)

theorem icsRange700 : ∀ i, 215191 ≤ i → i < 215691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 215191 500 = true)

theorem icsRange701 : ∀ i, 215691 ≤ i → i < 216191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 215691 500 = true)

theorem icsRange702 : ∀ i, 216191 ≤ i → i < 216691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 216191 500 = true)

theorem icsRange703 : ∀ i, 216691 ≤ i → i < 217191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 216691 500 = true)

theorem icsRange704 : ∀ i, 217191 ≤ i → i < 217691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 217191 500 = true)

theorem icsRange705 : ∀ i, 217691 ≤ i → i < 218191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 217691 500 = true)

theorem icsSpan116 : ∀ i, 213691 ≤ i → i < 218191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h214191 : i < 214191
  · exact icsRange697 i (by omega) h214191
  by_cases h214691 : i < 214691
  · exact icsRange698 i (by omega) h214691
  by_cases h215191 : i < 215191
  · exact icsRange699 i (by omega) h215191
  by_cases h215691 : i < 215691
  · exact icsRange700 i (by omega) h215691
  by_cases h216191 : i < 216191
  · exact icsRange701 i (by omega) h216191
  by_cases h216691 : i < 216691
  · exact icsRange702 i (by omega) h216691
  by_cases h217191 : i < 217191
  · exact icsRange703 i (by omega) h217191
  by_cases h217691 : i < 217691
  · exact icsRange704 i (by omega) h217691
  exact icsRange705 i (by omega) (by omega)

end Ant
