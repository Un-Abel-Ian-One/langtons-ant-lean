import LplCerts.ImpCases.Data

/-! Node checks 430454–434953 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1168 : ∀ i, 430454 ≤ i → i < 430954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 430454 500 = true)

theorem icsRange1169 : ∀ i, 430954 ≤ i → i < 431454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 430954 500 = true)

theorem icsRange1170 : ∀ i, 431454 ≤ i → i < 431954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 431454 500 = true)

theorem icsRange1171 : ∀ i, 431954 ≤ i → i < 432454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 431954 500 = true)

theorem icsRange1172 : ∀ i, 432454 ≤ i → i < 432954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 432454 500 = true)

theorem icsRange1173 : ∀ i, 432954 ≤ i → i < 433454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 432954 500 = true)

theorem icsRange1174 : ∀ i, 433454 ≤ i → i < 433954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 433454 500 = true)

theorem icsRange1175 : ∀ i, 433954 ≤ i → i < 434454 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 433954 500 = true)

theorem icsRange1176 : ∀ i, 434454 ≤ i → i < 434954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 434454 500 = true)

theorem icsSpan175 : ∀ i, 430454 ≤ i → i < 434954 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h430954 : i < 430954
  · exact icsRange1168 i (by omega) h430954
  by_cases h431454 : i < 431454
  · exact icsRange1169 i (by omega) h431454
  by_cases h431954 : i < 431954
  · exact icsRange1170 i (by omega) h431954
  by_cases h432454 : i < 432454
  · exact icsRange1171 i (by omega) h432454
  by_cases h432954 : i < 432954
  · exact icsRange1172 i (by omega) h432954
  by_cases h433454 : i < 433454
  · exact icsRange1173 i (by omega) h433454
  by_cases h433954 : i < 433954
  · exact icsRange1174 i (by omega) h433954
  by_cases h434454 : i < 434454
  · exact icsRange1175 i (by omega) h434454
  exact icsRange1176 i (by omega) (by omega)

end Ant
