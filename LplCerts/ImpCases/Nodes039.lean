import LplCerts.ImpCases.Data

/-! Node checks 26409–27078 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange196 : ∀ i, 26409 ≤ i → i < 26651 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 26409 242 = true)

theorem icsRange197 : ∀ i, 26651 ≤ i → i < 26910 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 26651 259 = true)

theorem icsRange198 : ∀ i, 26910 ≤ i → i < 26971 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 26910 61 = true)

theorem icsRange199 : ∀ i, 26971 ≤ i → i < 27018 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 26971 47 = true)

theorem icsRange200 : ∀ i, 27018 ≤ i → i < 27079 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 27018 61 = true)

theorem icsSpan39 : ∀ i, 26409 ≤ i → i < 27079 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h26651 : i < 26651
  · exact icsRange196 i (by omega) h26651
  by_cases h26910 : i < 26910
  · exact icsRange197 i (by omega) h26910
  by_cases h26971 : i < 26971
  · exact icsRange198 i (by omega) h26971
  by_cases h27018 : i < 27018
  · exact icsRange199 i (by omega) h27018
  exact icsRange200 i (by omega) (by omega)

end Ant
