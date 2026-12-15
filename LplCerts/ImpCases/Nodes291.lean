import LplCerts.ImpCases.Data

/-! Node checks 908260–911759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2138 : ∀ i, 908260 ≤ i → i < 908760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 908260 500 = true)

theorem icsRange2139 : ∀ i, 908760 ≤ i → i < 909260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 908760 500 = true)

theorem icsRange2140 : ∀ i, 909260 ≤ i → i < 909760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 909260 500 = true)

theorem icsRange2141 : ∀ i, 909760 ≤ i → i < 910260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 909760 500 = true)

theorem icsRange2142 : ∀ i, 910260 ≤ i → i < 910760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 910260 500 = true)

theorem icsRange2143 : ∀ i, 910760 ≤ i → i < 911260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 910760 500 = true)

theorem icsRange2144 : ∀ i, 911260 ≤ i → i < 911760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 911260 500 = true)

theorem icsSpan291 : ∀ i, 908260 ≤ i → i < 911760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h908760 : i < 908760
  · exact icsRange2138 i (by omega) h908760
  by_cases h909260 : i < 909260
  · exact icsRange2139 i (by omega) h909260
  by_cases h909760 : i < 909760
  · exact icsRange2140 i (by omega) h909760
  by_cases h910260 : i < 910260
  · exact icsRange2141 i (by omega) h910260
  by_cases h910760 : i < 910760
  · exact icsRange2142 i (by omega) h910760
  by_cases h911260 : i < 911260
  · exact icsRange2143 i (by omega) h911260
  exact icsRange2144 i (by omega) (by omega)

end Ant
