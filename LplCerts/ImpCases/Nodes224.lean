import LplCerts.ImpCases.Data

/-! Node checks 637562–639841 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1591 : ∀ i, 637562 ≤ i → i < 638062 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 637562 500 = true)

theorem icsRange1592 : ∀ i, 638062 ≤ i → i < 638562 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 638062 500 = true)

theorem icsRange1593 : ∀ i, 638562 ≤ i → i < 639062 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 638562 500 = true)

theorem icsRange1594 : ∀ i, 639062 ≤ i → i < 639562 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 639062 500 = true)

theorem icsRange1595 : ∀ i, 639562 ≤ i → i < 639811 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 639562 249 = true)

theorem icsRange1596 : ∀ i, 639811 ≤ i → i < 639842 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 639811 31 = true)

theorem icsSpan224 : ∀ i, 637562 ≤ i → i < 639842 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h638062 : i < 638062
  · exact icsRange1591 i (by omega) h638062
  by_cases h638562 : i < 638562
  · exact icsRange1592 i (by omega) h638562
  by_cases h639062 : i < 639062
  · exact icsRange1593 i (by omega) h639062
  by_cases h639562 : i < 639562
  · exact icsRange1594 i (by omega) h639562
  by_cases h639811 : i < 639811
  · exact icsRange1595 i (by omega) h639811
  exact icsRange1596 i (by omega) (by omega)

end Ant
