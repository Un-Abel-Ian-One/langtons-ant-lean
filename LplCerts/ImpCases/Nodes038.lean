import LplCerts.ImpCases.Data

/-! Node checks 25105–26408 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange191 : ∀ i, 25105 ≤ i → i < 25316 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 25105 211 = true)

theorem icsRange192 : ∀ i, 25316 ≤ i → i < 25522 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 25316 206 = true)

theorem icsRange193 : ∀ i, 25522 ≤ i → i < 25872 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 25522 350 = true)

theorem icsRange194 : ∀ i, 25872 ≤ i → i < 26148 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 25872 276 = true)

theorem icsRange195 : ∀ i, 26148 ≤ i → i < 26409 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 26148 261 = true)

theorem icsSpan38 : ∀ i, 25105 ≤ i → i < 26409 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h25316 : i < 25316
  · exact icsRange191 i (by omega) h25316
  by_cases h25522 : i < 25522
  · exact icsRange192 i (by omega) h25522
  by_cases h25872 : i < 25872
  · exact icsRange193 i (by omega) h25872
  by_cases h26148 : i < 26148
  · exact icsRange194 i (by omega) h26148
  exact icsRange195 i (by omega) (by omega)

end Ant
