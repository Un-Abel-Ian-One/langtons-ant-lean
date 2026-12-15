import LplCerts.ImpCases.Data

/-! Node checks 863760–867759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2049 : ∀ i, 863760 ≤ i → i < 864260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 863760 500 = true)

theorem icsRange2050 : ∀ i, 864260 ≤ i → i < 864760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 864260 500 = true)

theorem icsRange2051 : ∀ i, 864760 ≤ i → i < 865260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 864760 500 = true)

theorem icsRange2052 : ∀ i, 865260 ≤ i → i < 865760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 865260 500 = true)

theorem icsRange2053 : ∀ i, 865760 ≤ i → i < 866260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 865760 500 = true)

theorem icsRange2054 : ∀ i, 866260 ≤ i → i < 866760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 866260 500 = true)

theorem icsRange2055 : ∀ i, 866760 ≤ i → i < 867260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 866760 500 = true)

theorem icsRange2056 : ∀ i, 867260 ≤ i → i < 867760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 867260 500 = true)

theorem icsSpan279 : ∀ i, 863760 ≤ i → i < 867760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h864260 : i < 864260
  · exact icsRange2049 i (by omega) h864260
  by_cases h864760 : i < 864760
  · exact icsRange2050 i (by omega) h864760
  by_cases h865260 : i < 865260
  · exact icsRange2051 i (by omega) h865260
  by_cases h865760 : i < 865760
  · exact icsRange2052 i (by omega) h865760
  by_cases h866260 : i < 866260
  · exact icsRange2053 i (by omega) h866260
  by_cases h866760 : i < 866760
  · exact icsRange2054 i (by omega) h866760
  by_cases h867260 : i < 867260
  · exact icsRange2055 i (by omega) h867260
  exact icsRange2056 i (by omega) (by omega)

end Ant
