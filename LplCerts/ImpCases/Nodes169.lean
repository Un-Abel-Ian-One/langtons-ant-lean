import LplCerts.ImpCases.Data

/-! Node checks 406056–410055 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1117 : ∀ i, 406056 ≤ i → i < 406556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 406056 500 = true)

theorem icsRange1118 : ∀ i, 406556 ≤ i → i < 407056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 406556 500 = true)

theorem icsRange1119 : ∀ i, 407056 ≤ i → i < 407556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 407056 500 = true)

theorem icsRange1120 : ∀ i, 407556 ≤ i → i < 408056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 407556 500 = true)

theorem icsRange1121 : ∀ i, 408056 ≤ i → i < 408556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 408056 500 = true)

theorem icsRange1122 : ∀ i, 408556 ≤ i → i < 409056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 408556 500 = true)

theorem icsRange1123 : ∀ i, 409056 ≤ i → i < 409556 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 409056 500 = true)

theorem icsRange1124 : ∀ i, 409556 ≤ i → i < 410056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 409556 500 = true)

theorem icsSpan169 : ∀ i, 406056 ≤ i → i < 410056 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h406556 : i < 406556
  · exact icsRange1117 i (by omega) h406556
  by_cases h407056 : i < 407056
  · exact icsRange1118 i (by omega) h407056
  by_cases h407556 : i < 407556
  · exact icsRange1119 i (by omega) h407556
  by_cases h408056 : i < 408056
  · exact icsRange1120 i (by omega) h408056
  by_cases h408556 : i < 408556
  · exact icsRange1121 i (by omega) h408556
  by_cases h409056 : i < 409056
  · exact icsRange1122 i (by omega) h409056
  by_cases h409556 : i < 409556
  · exact icsRange1123 i (by omega) h409556
  exact icsRange1124 i (by omega) (by omega)

end Ant
