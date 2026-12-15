import LplCerts.ImpCases.Data

/-! Node checks 875760–879759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2073 : ∀ i, 875760 ≤ i → i < 876260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 875760 500 = true)

theorem icsRange2074 : ∀ i, 876260 ≤ i → i < 876760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 876260 500 = true)

theorem icsRange2075 : ∀ i, 876760 ≤ i → i < 877260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 876760 500 = true)

theorem icsRange2076 : ∀ i, 877260 ≤ i → i < 877760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 877260 500 = true)

theorem icsRange2077 : ∀ i, 877760 ≤ i → i < 878260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 877760 500 = true)

theorem icsRange2078 : ∀ i, 878260 ≤ i → i < 878760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 878260 500 = true)

theorem icsRange2079 : ∀ i, 878760 ≤ i → i < 879260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 878760 500 = true)

theorem icsRange2080 : ∀ i, 879260 ≤ i → i < 879760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 879260 500 = true)

theorem icsSpan282 : ∀ i, 875760 ≤ i → i < 879760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h876260 : i < 876260
  · exact icsRange2073 i (by omega) h876260
  by_cases h876760 : i < 876760
  · exact icsRange2074 i (by omega) h876760
  by_cases h877260 : i < 877260
  · exact icsRange2075 i (by omega) h877260
  by_cases h877760 : i < 877760
  · exact icsRange2076 i (by omega) h877760
  by_cases h878260 : i < 878260
  · exact icsRange2077 i (by omega) h878260
  by_cases h878760 : i < 878760
  · exact icsRange2078 i (by omega) h878760
  by_cases h879260 : i < 879260
  · exact icsRange2079 i (by omega) h879260
  exact icsRange2080 i (by omega) (by omega)

end Ant
