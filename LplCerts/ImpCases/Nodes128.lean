import LplCerts.ImpCases.Data

/-! Node checks 251226–256725 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange783 : ∀ i, 251226 ≤ i → i < 251726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 251226 500 = true)

theorem icsRange784 : ∀ i, 251726 ≤ i → i < 252226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 251726 500 = true)

theorem icsRange785 : ∀ i, 252226 ≤ i → i < 252726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 252226 500 = true)

theorem icsRange786 : ∀ i, 252726 ≤ i → i < 253226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 252726 500 = true)

theorem icsRange787 : ∀ i, 253226 ≤ i → i < 253726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 253226 500 = true)

theorem icsRange788 : ∀ i, 253726 ≤ i → i < 254226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 253726 500 = true)

theorem icsRange789 : ∀ i, 254226 ≤ i → i < 254726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 254226 500 = true)

theorem icsRange790 : ∀ i, 254726 ≤ i → i < 255226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 254726 500 = true)

theorem icsRange791 : ∀ i, 255226 ≤ i → i < 255726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 255226 500 = true)

theorem icsRange792 : ∀ i, 255726 ≤ i → i < 256226 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 255726 500 = true)

theorem icsRange793 : ∀ i, 256226 ≤ i → i < 256726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 256226 500 = true)

theorem icsSpan128 : ∀ i, 251226 ≤ i → i < 256726 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h251726 : i < 251726
  · exact icsRange783 i (by omega) h251726
  by_cases h252226 : i < 252226
  · exact icsRange784 i (by omega) h252226
  by_cases h252726 : i < 252726
  · exact icsRange785 i (by omega) h252726
  by_cases h253226 : i < 253226
  · exact icsRange786 i (by omega) h253226
  by_cases h253726 : i < 253726
  · exact icsRange787 i (by omega) h253726
  by_cases h254226 : i < 254226
  · exact icsRange788 i (by omega) h254226
  by_cases h254726 : i < 254726
  · exact icsRange789 i (by omega) h254726
  by_cases h255226 : i < 255226
  · exact icsRange790 i (by omega) h255226
  by_cases h255726 : i < 255726
  · exact icsRange791 i (by omega) h255726
  by_cases h256226 : i < 256226
  · exact icsRange792 i (by omega) h256226
  exact icsRange793 i (by omega) (by omega)

end Ant
