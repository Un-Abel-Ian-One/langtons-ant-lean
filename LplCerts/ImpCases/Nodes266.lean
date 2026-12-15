import LplCerts.ImpCases.Data

/-! Node checks 810260–814759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1942 : ∀ i, 810260 ≤ i → i < 810760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 810260 500 = true)

theorem icsRange1943 : ∀ i, 810760 ≤ i → i < 811260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 810760 500 = true)

theorem icsRange1944 : ∀ i, 811260 ≤ i → i < 811760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 811260 500 = true)

theorem icsRange1945 : ∀ i, 811760 ≤ i → i < 812260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 811760 500 = true)

theorem icsRange1946 : ∀ i, 812260 ≤ i → i < 812760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 812260 500 = true)

theorem icsRange1947 : ∀ i, 812760 ≤ i → i < 813260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 812760 500 = true)

theorem icsRange1948 : ∀ i, 813260 ≤ i → i < 813760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 813260 500 = true)

theorem icsRange1949 : ∀ i, 813760 ≤ i → i < 814260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 813760 500 = true)

theorem icsRange1950 : ∀ i, 814260 ≤ i → i < 814760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 814260 500 = true)

theorem icsSpan266 : ∀ i, 810260 ≤ i → i < 814760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h810760 : i < 810760
  · exact icsRange1942 i (by omega) h810760
  by_cases h811260 : i < 811260
  · exact icsRange1943 i (by omega) h811260
  by_cases h811760 : i < 811760
  · exact icsRange1944 i (by omega) h811760
  by_cases h812260 : i < 812260
  · exact icsRange1945 i (by omega) h812260
  by_cases h812760 : i < 812760
  · exact icsRange1946 i (by omega) h812760
  by_cases h813260 : i < 813260
  · exact icsRange1947 i (by omega) h813260
  by_cases h813760 : i < 813760
  · exact icsRange1948 i (by omega) h813760
  by_cases h814260 : i < 814260
  · exact icsRange1949 i (by omega) h814260
  exact icsRange1950 i (by omega) (by omega)

end Ant
