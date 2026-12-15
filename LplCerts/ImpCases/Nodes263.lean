import LplCerts.ImpCases.Data

/-! Node checks 797760–801759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1917 : ∀ i, 797760 ≤ i → i < 798260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 797760 500 = true)

theorem icsRange1918 : ∀ i, 798260 ≤ i → i < 798760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 798260 500 = true)

theorem icsRange1919 : ∀ i, 798760 ≤ i → i < 799260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 798760 500 = true)

theorem icsRange1920 : ∀ i, 799260 ≤ i → i < 799760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 799260 500 = true)

theorem icsRange1921 : ∀ i, 799760 ≤ i → i < 800260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 799760 500 = true)

theorem icsRange1922 : ∀ i, 800260 ≤ i → i < 800760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 800260 500 = true)

theorem icsRange1923 : ∀ i, 800760 ≤ i → i < 801260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 800760 500 = true)

theorem icsRange1924 : ∀ i, 801260 ≤ i → i < 801760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 801260 500 = true)

theorem icsSpan263 : ∀ i, 797760 ≤ i → i < 801760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h798260 : i < 798260
  · exact icsRange1917 i (by omega) h798260
  by_cases h798760 : i < 798760
  · exact icsRange1918 i (by omega) h798760
  by_cases h799260 : i < 799260
  · exact icsRange1919 i (by omega) h799260
  by_cases h799760 : i < 799760
  · exact icsRange1920 i (by omega) h799760
  by_cases h800260 : i < 800260
  · exact icsRange1921 i (by omega) h800260
  by_cases h800760 : i < 800760
  · exact icsRange1922 i (by omega) h800760
  by_cases h801260 : i < 801260
  · exact icsRange1923 i (by omega) h801260
  exact icsRange1924 i (by omega) (by omega)

end Ant
