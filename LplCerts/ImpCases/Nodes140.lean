import LplCerts.ImpCases.Data

/-! Node checks 295037–299002 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange878 : ∀ i, 295037 ≤ i → i < 295054 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 295037 17 = true)

theorem icsRange879 : ∀ i, 295054 ≤ i → i < 295503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 295054 449 = true)

theorem icsRange880 : ∀ i, 295503 ≤ i → i < 296003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 295503 500 = true)

theorem icsRange881 : ∀ i, 296003 ≤ i → i < 296503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 296003 500 = true)

theorem icsRange882 : ∀ i, 296503 ≤ i → i < 297003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 296503 500 = true)

theorem icsRange883 : ∀ i, 297003 ≤ i → i < 297503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 297003 500 = true)

theorem icsRange884 : ∀ i, 297503 ≤ i → i < 298003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 297503 500 = true)

theorem icsRange885 : ∀ i, 298003 ≤ i → i < 298503 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 298003 500 = true)

theorem icsRange886 : ∀ i, 298503 ≤ i → i < 299003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 298503 500 = true)

theorem icsSpan140 : ∀ i, 295037 ≤ i → i < 299003 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h295054 : i < 295054
  · exact icsRange878 i (by omega) h295054
  by_cases h295503 : i < 295503
  · exact icsRange879 i (by omega) h295503
  by_cases h296003 : i < 296003
  · exact icsRange880 i (by omega) h296003
  by_cases h296503 : i < 296503
  · exact icsRange881 i (by omega) h296503
  by_cases h297003 : i < 297003
  · exact icsRange882 i (by omega) h297003
  by_cases h297503 : i < 297503
  · exact icsRange883 i (by omega) h297503
  by_cases h298003 : i < 298003
  · exact icsRange884 i (by omega) h298003
  by_cases h298503 : i < 298503
  · exact icsRange885 i (by omega) h298503
  exact icsRange886 i (by omega) (by omega)

end Ant
