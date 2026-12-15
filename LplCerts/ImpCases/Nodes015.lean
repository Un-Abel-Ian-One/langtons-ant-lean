import LplCerts.ImpCases.Data

/-! Node checks 4238–5310 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange75 : ∀ i, 4238 ≤ i → i < 4620 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 4238 382 = true)

theorem icsRange76 : ∀ i, 4620 ≤ i → i < 4816 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 4620 196 = true)

theorem icsRange77 : ∀ i, 4816 ≤ i → i < 4984 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 4816 168 = true)

theorem icsRange78 : ∀ i, 4984 ≤ i → i < 5158 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 4984 174 = true)

theorem icsRange79 : ∀ i, 5158 ≤ i → i < 5311 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 5158 153 = true)

theorem icsSpan15 : ∀ i, 4238 ≤ i → i < 5311 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h4620 : i < 4620
  · exact icsRange75 i (by omega) h4620
  by_cases h4816 : i < 4816
  · exact icsRange76 i (by omega) h4816
  by_cases h4984 : i < 4984
  · exact icsRange77 i (by omega) h4984
  by_cases h5158 : i < 5158
  · exact icsRange78 i (by omega) h5158
  exact icsRange79 i (by omega) (by omega)

end Ant
