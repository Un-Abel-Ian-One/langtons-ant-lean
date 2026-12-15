import LplCerts.ImpCases.Data

/-! Node checks 309940–314458 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange910 : ∀ i, 309940 ≤ i → i < 309959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 309940 19 = true)

theorem icsRange911 : ∀ i, 309959 ≤ i → i < 310459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 309959 500 = true)

theorem icsRange912 : ∀ i, 310459 ≤ i → i < 310959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 310459 500 = true)

theorem icsRange913 : ∀ i, 310959 ≤ i → i < 311459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 310959 500 = true)

theorem icsRange914 : ∀ i, 311459 ≤ i → i < 311959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 311459 500 = true)

theorem icsRange915 : ∀ i, 311959 ≤ i → i < 312459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 311959 500 = true)

theorem icsRange916 : ∀ i, 312459 ≤ i → i < 312959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 312459 500 = true)

theorem icsRange917 : ∀ i, 312959 ≤ i → i < 313459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 312959 500 = true)

theorem icsRange918 : ∀ i, 313459 ≤ i → i < 313959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 313459 500 = true)

theorem icsRange919 : ∀ i, 313959 ≤ i → i < 314459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 313959 500 = true)

theorem icsSpan144 : ∀ i, 309940 ≤ i → i < 314459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h309959 : i < 309959
  · exact icsRange910 i (by omega) h309959
  by_cases h310459 : i < 310459
  · exact icsRange911 i (by omega) h310459
  by_cases h310959 : i < 310959
  · exact icsRange912 i (by omega) h310959
  by_cases h311459 : i < 311459
  · exact icsRange913 i (by omega) h311459
  by_cases h311959 : i < 311959
  · exact icsRange914 i (by omega) h311959
  by_cases h312459 : i < 312459
  · exact icsRange915 i (by omega) h312459
  by_cases h312959 : i < 312959
  · exact icsRange916 i (by omega) h312959
  by_cases h313459 : i < 313459
  · exact icsRange917 i (by omega) h313459
  by_cases h313959 : i < 313959
  · exact icsRange918 i (by omega) h313959
  exact icsRange919 i (by omega) (by omega)

end Ant
