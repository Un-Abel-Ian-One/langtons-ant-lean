import LplCerts.ImpCases.Data

/-! Node checks 32817–35377 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange227 : ∀ i, 32817 ≤ i → i < 32838 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 32817 21 = true)

theorem icsRange228 : ∀ i, 32838 ≤ i → i < 32878 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 32838 40 = true)

theorem icsRange229 : ∀ i, 32878 ≤ i → i < 33378 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 32878 500 = true)

theorem icsRange230 : ∀ i, 33378 ≤ i → i < 33878 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 33378 500 = true)

theorem icsRange231 : ∀ i, 33878 ≤ i → i < 34378 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 33878 500 = true)

theorem icsRange232 : ∀ i, 34378 ≤ i → i < 34878 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 34378 500 = true)

theorem icsRange233 : ∀ i, 34878 ≤ i → i < 35378 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 34878 500 = true)

theorem icsSpan45 : ∀ i, 32817 ≤ i → i < 35378 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h32838 : i < 32838
  · exact icsRange227 i (by omega) h32838
  by_cases h32878 : i < 32878
  · exact icsRange228 i (by omega) h32878
  by_cases h33378 : i < 33378
  · exact icsRange229 i (by omega) h33378
  by_cases h33878 : i < 33878
  · exact icsRange230 i (by omega) h33878
  by_cases h34378 : i < 34378
  · exact icsRange231 i (by omega) h34378
  by_cases h34878 : i < 34878
  · exact icsRange232 i (by omega) h34878
  exact icsRange233 i (by omega) (by omega)

end Ant
