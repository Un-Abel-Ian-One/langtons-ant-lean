import LplCerts.ImpCases.Data

/-! Node checks 37612–38864 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange239 : ∀ i, 37612 ≤ i → i < 38075 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 37612 463 = true)

theorem icsRange240 : ∀ i, 38075 ≤ i → i < 38274 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 38075 199 = true)

theorem icsRange241 : ∀ i, 38274 ≤ i → i < 38708 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 38274 434 = true)

theorem icsRange242 : ∀ i, 38708 ≤ i → i < 38797 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 38708 89 = true)

theorem icsRange243 : ∀ i, 38797 ≤ i → i < 38865 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 38797 68 = true)

theorem icsSpan47 : ∀ i, 37612 ≤ i → i < 38865 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h38075 : i < 38075
  · exact icsRange239 i (by omega) h38075
  by_cases h38274 : i < 38274
  · exact icsRange240 i (by omega) h38274
  by_cases h38708 : i < 38708
  · exact icsRange241 i (by omega) h38708
  by_cases h38797 : i < 38797
  · exact icsRange242 i (by omega) h38797
  exact icsRange243 i (by omega) (by omega)

end Ant
