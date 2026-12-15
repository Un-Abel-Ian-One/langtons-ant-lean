import LplCerts.ImpCases.Data

/-! Node checks 319459–322958 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange930 : ∀ i, 319459 ≤ i → i < 319959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 319459 500 = true)

theorem icsRange931 : ∀ i, 319959 ≤ i → i < 320459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 319959 500 = true)

theorem icsRange932 : ∀ i, 320459 ≤ i → i < 320959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 320459 500 = true)

theorem icsRange933 : ∀ i, 320959 ≤ i → i < 321459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 320959 500 = true)

theorem icsRange934 : ∀ i, 321459 ≤ i → i < 321959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 321459 500 = true)

theorem icsRange935 : ∀ i, 321959 ≤ i → i < 322459 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 321959 500 = true)

theorem icsRange936 : ∀ i, 322459 ≤ i → i < 322959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 322459 500 = true)

theorem icsSpan146 : ∀ i, 319459 ≤ i → i < 322959 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h319959 : i < 319959
  · exact icsRange930 i (by omega) h319959
  by_cases h320459 : i < 320459
  · exact icsRange931 i (by omega) h320459
  by_cases h320959 : i < 320959
  · exact icsRange932 i (by omega) h320959
  by_cases h321459 : i < 321459
  · exact icsRange933 i (by omega) h321459
  by_cases h321959 : i < 321959
  · exact icsRange934 i (by omega) h321959
  by_cases h322459 : i < 322459
  · exact icsRange935 i (by omega) h322459
  exact icsRange936 i (by omega) (by omega)

end Ant
