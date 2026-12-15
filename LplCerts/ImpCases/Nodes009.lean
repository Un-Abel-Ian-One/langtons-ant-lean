import LplCerts.ImpCases.Data

/-! Node checks 1939–2444 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange45 : ∀ i, 1939 ≤ i → i < 1980 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1939 41 = true)

theorem icsRange46 : ∀ i, 1980 ≤ i → i < 1998 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1980 18 = true)

theorem icsRange47 : ∀ i, 1998 ≤ i → i < 2214 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 1998 216 = true)

theorem icsRange48 : ∀ i, 2214 ≤ i → i < 2329 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2214 115 = true)

theorem icsRange49 : ∀ i, 2329 ≤ i → i < 2445 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 2329 116 = true)

theorem icsSpan9 : ∀ i, 1939 ≤ i → i < 2445 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h1980 : i < 1980
  · exact icsRange45 i (by omega) h1980
  by_cases h1998 : i < 1998
  · exact icsRange46 i (by omega) h1998
  by_cases h2214 : i < 2214
  · exact icsRange47 i (by omega) h2214
  by_cases h2329 : i < 2329
  · exact icsRange48 i (by omega) h2329
  exact icsRange49 i (by omega) (by omega)

end Ant
