import LplCerts.ImpCases.Data

/-! Node checks 835760–839759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1993 : ∀ i, 835760 ≤ i → i < 836260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 835760 500 = true)

theorem icsRange1994 : ∀ i, 836260 ≤ i → i < 836760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 836260 500 = true)

theorem icsRange1995 : ∀ i, 836760 ≤ i → i < 837260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 836760 500 = true)

theorem icsRange1996 : ∀ i, 837260 ≤ i → i < 837760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 837260 500 = true)

theorem icsRange1997 : ∀ i, 837760 ≤ i → i < 838260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 837760 500 = true)

theorem icsRange1998 : ∀ i, 838260 ≤ i → i < 838760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 838260 500 = true)

theorem icsRange1999 : ∀ i, 838760 ≤ i → i < 839260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 838760 500 = true)

theorem icsRange2000 : ∀ i, 839260 ≤ i → i < 839760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 839260 500 = true)

theorem icsSpan272 : ∀ i, 835760 ≤ i → i < 839760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h836260 : i < 836260
  · exact icsRange1993 i (by omega) h836260
  by_cases h836760 : i < 836760
  · exact icsRange1994 i (by omega) h836760
  by_cases h837260 : i < 837260
  · exact icsRange1995 i (by omega) h837260
  by_cases h837760 : i < 837760
  · exact icsRange1996 i (by omega) h837760
  by_cases h838260 : i < 838260
  · exact icsRange1997 i (by omega) h838260
  by_cases h838760 : i < 838760
  · exact icsRange1998 i (by omega) h838760
  by_cases h839260 : i < 839260
  · exact icsRange1999 i (by omega) h839260
  exact icsRange2000 i (by omega) (by omega)

end Ant
