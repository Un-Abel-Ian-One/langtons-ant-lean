import LplCerts.ImpCases.Data

/-! Node checks 152815–157338 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange557 : ∀ i, 152815 ≤ i → i < 152839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 152815 24 = true)

theorem icsRange558 : ∀ i, 152839 ≤ i → i < 153339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 152839 500 = true)

theorem icsRange559 : ∀ i, 153339 ≤ i → i < 153839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 153339 500 = true)

theorem icsRange560 : ∀ i, 153839 ≤ i → i < 154339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 153839 500 = true)

theorem icsRange561 : ∀ i, 154339 ≤ i → i < 154839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 154339 500 = true)

theorem icsRange562 : ∀ i, 154839 ≤ i → i < 155339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 154839 500 = true)

theorem icsRange563 : ∀ i, 155339 ≤ i → i < 155839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 155339 500 = true)

theorem icsRange564 : ∀ i, 155839 ≤ i → i < 156339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 155839 500 = true)

theorem icsRange565 : ∀ i, 156339 ≤ i → i < 156839 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 156339 500 = true)

theorem icsRange566 : ∀ i, 156839 ≤ i → i < 157339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 156839 500 = true)

theorem icsSpan98 : ∀ i, 152815 ≤ i → i < 157339 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h152839 : i < 152839
  · exact icsRange557 i (by omega) h152839
  by_cases h153339 : i < 153339
  · exact icsRange558 i (by omega) h153339
  by_cases h153839 : i < 153839
  · exact icsRange559 i (by omega) h153839
  by_cases h154339 : i < 154339
  · exact icsRange560 i (by omega) h154339
  by_cases h154839 : i < 154839
  · exact icsRange561 i (by omega) h154839
  by_cases h155339 : i < 155339
  · exact icsRange562 i (by omega) h155339
  by_cases h155839 : i < 155839
  · exact icsRange563 i (by omega) h155839
  by_cases h156339 : i < 156339
  · exact icsRange564 i (by omega) h156339
  by_cases h156839 : i < 156839
  · exact icsRange565 i (by omega) h156839
  exact icsRange566 i (by omega) (by omega)

end Ant
