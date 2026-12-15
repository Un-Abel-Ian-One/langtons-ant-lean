import LplCerts.ImpCases.Data

/-! Node checks 843760–847759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2009 : ∀ i, 843760 ≤ i → i < 844260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 843760 500 = true)

theorem icsRange2010 : ∀ i, 844260 ≤ i → i < 844760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 844260 500 = true)

theorem icsRange2011 : ∀ i, 844760 ≤ i → i < 845260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 844760 500 = true)

theorem icsRange2012 : ∀ i, 845260 ≤ i → i < 845760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 845260 500 = true)

theorem icsRange2013 : ∀ i, 845760 ≤ i → i < 846260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 845760 500 = true)

theorem icsRange2014 : ∀ i, 846260 ≤ i → i < 846760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 846260 500 = true)

theorem icsRange2015 : ∀ i, 846760 ≤ i → i < 847260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 846760 500 = true)

theorem icsRange2016 : ∀ i, 847260 ≤ i → i < 847760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 847260 500 = true)

theorem icsSpan274 : ∀ i, 843760 ≤ i → i < 847760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h844260 : i < 844260
  · exact icsRange2009 i (by omega) h844260
  by_cases h844760 : i < 844760
  · exact icsRange2010 i (by omega) h844760
  by_cases h845260 : i < 845260
  · exact icsRange2011 i (by omega) h845260
  by_cases h845760 : i < 845760
  · exact icsRange2012 i (by omega) h845760
  by_cases h846260 : i < 846260
  · exact icsRange2013 i (by omega) h846260
  by_cases h846760 : i < 846760
  · exact icsRange2014 i (by omega) h846760
  by_cases h847260 : i < 847260
  · exact icsRange2015 i (by omega) h847260
  exact icsRange2016 i (by omega) (by omega)

end Ant
