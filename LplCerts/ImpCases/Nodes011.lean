import LplCerts.ImpCases.Data

/-! Node checks 2840–2997 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange55 : ∀ i, 2840 ≤ i → i < 2878 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2840 38 = true)

theorem icsRange56 : ∀ i, 2878 ≤ i → i < 2893 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2878 15 = true)

theorem icsRange57 : ∀ i, 2893 ≤ i → i < 2966 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2893 73 = true)

theorem icsRange58 : ∀ i, 2966 ≤ i → i < 2980 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2966 14 = true)

theorem icsRange59 : ∀ i, 2980 ≤ i → i < 2998 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2980 18 = true)

theorem icsSpan11 : ∀ i, 2840 ≤ i → i < 2998 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h2878 : i < 2878
  · exact icsRange55 i (by omega) h2878
  by_cases h2893 : i < 2893
  · exact icsRange56 i (by omega) h2893
  by_cases h2966 : i < 2966
  · exact icsRange57 i (by omega) h2966
  by_cases h2980 : i < 2980
  · exact icsRange58 i (by omega) h2980
  exact icsRange59 i (by omega) (by omega)

end Ant
