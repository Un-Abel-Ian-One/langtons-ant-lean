import LplCerts.ImpCases.Data

/-! Node checks 63301–67800 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange329 : ∀ i, 63301 ≤ i → i < 63801 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 63301 500 = true)

theorem icsRange330 : ∀ i, 63801 ≤ i → i < 64301 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 63801 500 = true)

theorem icsRange331 : ∀ i, 64301 ≤ i → i < 64801 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 64301 500 = true)

theorem icsRange332 : ∀ i, 64801 ≤ i → i < 65301 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 64801 500 = true)

theorem icsRange333 : ∀ i, 65301 ≤ i → i < 65801 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 65301 500 = true)

theorem icsRange334 : ∀ i, 65801 ≤ i → i < 66301 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 65801 500 = true)

theorem icsRange335 : ∀ i, 66301 ≤ i → i < 66801 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 66301 500 = true)

theorem icsRange336 : ∀ i, 66801 ≤ i → i < 67301 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 66801 500 = true)

theorem icsRange337 : ∀ i, 67301 ≤ i → i < 67801 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 67301 500 = true)

theorem icsSpan63 : ∀ i, 63301 ≤ i → i < 67801 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h63801 : i < 63801
  · exact icsRange329 i (by omega) h63801
  by_cases h64301 : i < 64301
  · exact icsRange330 i (by omega) h64301
  by_cases h64801 : i < 64801
  · exact icsRange331 i (by omega) h64801
  by_cases h65301 : i < 65301
  · exact icsRange332 i (by omega) h65301
  by_cases h65801 : i < 65801
  · exact icsRange333 i (by omega) h65801
  by_cases h66301 : i < 66301
  · exact icsRange334 i (by omega) h66301
  by_cases h66801 : i < 66801
  · exact icsRange335 i (by omega) h66801
  by_cases h67301 : i < 67301
  · exact icsRange336 i (by omega) h67301
  exact icsRange337 i (by omega) (by omega)

end Ant
