import LplCerts.ImpCases.Data

/-! Node checks 5959–6902 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange90 : ∀ i, 5959 ≤ i → i < 5976 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5959 17 = true)

theorem icsRange91 : ∀ i, 5976 ≤ i → i < 5993 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5976 17 = true)

theorem icsRange92 : ∀ i, 5993 ≤ i → i < 6244 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5993 251 = true)

theorem icsRange93 : ∀ i, 6244 ≤ i → i < 6707 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 6244 463 = true)

theorem icsRange94 : ∀ i, 6707 ≤ i → i < 6903 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 6707 196 = true)

theorem icsSpan18 : ∀ i, 5959 ≤ i → i < 6903 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h5976 : i < 5976
  · exact icsRange90 i (by omega) h5976
  by_cases h5993 : i < 5993
  · exact icsRange91 i (by omega) h5993
  by_cases h6244 : i < 6244
  · exact icsRange92 i (by omega) h6244
  by_cases h6707 : i < 6707
  · exact icsRange93 i (by omega) h6707
  exact icsRange94 i (by omega) (by omega)

end Ant
