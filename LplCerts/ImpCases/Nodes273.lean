import LplCerts.ImpCases.Data

/-! Node checks 839760–843759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2001 : ∀ i, 839760 ≤ i → i < 840260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 839760 500 = true)

theorem icsRange2002 : ∀ i, 840260 ≤ i → i < 840760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 840260 500 = true)

theorem icsRange2003 : ∀ i, 840760 ≤ i → i < 841260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 840760 500 = true)

theorem icsRange2004 : ∀ i, 841260 ≤ i → i < 841760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 841260 500 = true)

theorem icsRange2005 : ∀ i, 841760 ≤ i → i < 842260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 841760 500 = true)

theorem icsRange2006 : ∀ i, 842260 ≤ i → i < 842760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 842260 500 = true)

theorem icsRange2007 : ∀ i, 842760 ≤ i → i < 843260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 842760 500 = true)

theorem icsRange2008 : ∀ i, 843260 ≤ i → i < 843760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 843260 500 = true)

theorem icsSpan273 : ∀ i, 839760 ≤ i → i < 843760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h840260 : i < 840260
  · exact icsRange2001 i (by omega) h840260
  by_cases h840760 : i < 840760
  · exact icsRange2002 i (by omega) h840760
  by_cases h841260 : i < 841260
  · exact icsRange2003 i (by omega) h841260
  by_cases h841760 : i < 841760
  · exact icsRange2004 i (by omega) h841760
  by_cases h842260 : i < 842260
  · exact icsRange2005 i (by omega) h842260
  by_cases h842760 : i < 842760
  · exact icsRange2006 i (by omega) h842760
  by_cases h843260 : i < 843260
  · exact icsRange2007 i (by omega) h843260
  exact icsRange2008 i (by omega) (by omega)

end Ant
