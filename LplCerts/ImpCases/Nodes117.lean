import LplCerts.ImpCases.Data

/-! Node checks 218191–221011 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange706 : ∀ i, 218191 ≤ i → i < 218691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 218191 500 = true)

theorem icsRange707 : ∀ i, 218691 ≤ i → i < 219191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 218691 500 = true)

theorem icsRange708 : ∀ i, 219191 ≤ i → i < 219691 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 219191 500 = true)

theorem icsRange709 : ∀ i, 219691 ≤ i → i < 220191 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 219691 500 = true)

theorem icsRange710 : ∀ i, 220191 ≤ i → i < 220512 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 220191 321 = true)

theorem icsRange711 : ∀ i, 220512 ≤ i → i < 221012 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 220512 500 = true)

theorem icsSpan117 : ∀ i, 218191 ≤ i → i < 221012 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h218691 : i < 218691
  · exact icsRange706 i (by omega) h218691
  by_cases h219191 : i < 219191
  · exact icsRange707 i (by omega) h219191
  by_cases h219691 : i < 219691
  · exact icsRange708 i (by omega) h219691
  by_cases h220191 : i < 220191
  · exact icsRange709 i (by omega) h220191
  by_cases h220512 : i < 220512
  · exact icsRange710 i (by omega) h220512
  exact icsRange711 i (by omega) (by omega)

end Ant
