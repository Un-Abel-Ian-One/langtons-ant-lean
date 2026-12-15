import LplCerts.ImpCases.Data

/-! Node checks 847760–851759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange2017 : ∀ i, 847760 ≤ i → i < 848260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 847760 500 = true)

theorem icsRange2018 : ∀ i, 848260 ≤ i → i < 848760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 848260 500 = true)

theorem icsRange2019 : ∀ i, 848760 ≤ i → i < 849260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 848760 500 = true)

theorem icsRange2020 : ∀ i, 849260 ≤ i → i < 849760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 849260 500 = true)

theorem icsRange2021 : ∀ i, 849760 ≤ i → i < 850260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 849760 500 = true)

theorem icsRange2022 : ∀ i, 850260 ≤ i → i < 850760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 850260 500 = true)

theorem icsRange2023 : ∀ i, 850760 ≤ i → i < 851260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 850760 500 = true)

theorem icsRange2024 : ∀ i, 851260 ≤ i → i < 851760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 851260 500 = true)

theorem icsSpan275 : ∀ i, 847760 ≤ i → i < 851760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h848260 : i < 848260
  · exact icsRange2017 i (by omega) h848260
  by_cases h848760 : i < 848760
  · exact icsRange2018 i (by omega) h848760
  by_cases h849260 : i < 849260
  · exact icsRange2019 i (by omega) h849260
  by_cases h849760 : i < 849760
  · exact icsRange2020 i (by omega) h849760
  by_cases h850260 : i < 850260
  · exact icsRange2021 i (by omega) h850260
  by_cases h850760 : i < 850760
  · exact icsRange2022 i (by omega) h850760
  by_cases h851260 : i < 851260
  · exact icsRange2023 i (by omega) h851260
  exact icsRange2024 i (by omega) (by omega)

end Ant
