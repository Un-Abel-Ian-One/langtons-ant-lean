import LplCerts.ImpCases.Data

/-! Node checks 871760–875759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2065 : ∀ i, 871760 ≤ i → i < 872260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 871760 500 = true)

theorem icsRange2066 : ∀ i, 872260 ≤ i → i < 872760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 872260 500 = true)

theorem icsRange2067 : ∀ i, 872760 ≤ i → i < 873260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 872760 500 = true)

theorem icsRange2068 : ∀ i, 873260 ≤ i → i < 873760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 873260 500 = true)

theorem icsRange2069 : ∀ i, 873760 ≤ i → i < 874260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 873760 500 = true)

theorem icsRange2070 : ∀ i, 874260 ≤ i → i < 874760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 874260 500 = true)

theorem icsRange2071 : ∀ i, 874760 ≤ i → i < 875260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 874760 500 = true)

theorem icsRange2072 : ∀ i, 875260 ≤ i → i < 875760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 875260 500 = true)

theorem icsSpan281 : ∀ i, 871760 ≤ i → i < 875760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h872260 : i < 872260
  · exact icsRange2065 i (by omega) h872260
  by_cases h872760 : i < 872760
  · exact icsRange2066 i (by omega) h872760
  by_cases h873260 : i < 873260
  · exact icsRange2067 i (by omega) h873260
  by_cases h873760 : i < 873760
  · exact icsRange2068 i (by omega) h873760
  by_cases h874260 : i < 874260
  · exact icsRange2069 i (by omega) h874260
  by_cases h874760 : i < 874760
  · exact icsRange2070 i (by omega) h874760
  by_cases h875260 : i < 875260
  · exact icsRange2071 i (by omega) h875260
  exact icsRange2072 i (by omega) (by omega)

end Ant
