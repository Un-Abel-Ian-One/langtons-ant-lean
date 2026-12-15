import LplCerts.ImpCases.Data

/-! Node checks 720382–724881 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1762 : ∀ i, 720382 ≤ i → i < 720882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 720382 500 = true)

theorem icsRange1763 : ∀ i, 720882 ≤ i → i < 721382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 720882 500 = true)

theorem icsRange1764 : ∀ i, 721382 ≤ i → i < 721882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 721382 500 = true)

theorem icsRange1765 : ∀ i, 721882 ≤ i → i < 722382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 721882 500 = true)

theorem icsRange1766 : ∀ i, 722382 ≤ i → i < 722882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 722382 500 = true)

theorem icsRange1767 : ∀ i, 722882 ≤ i → i < 723382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 722882 500 = true)

theorem icsRange1768 : ∀ i, 723382 ≤ i → i < 723882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 723382 500 = true)

theorem icsRange1769 : ∀ i, 723882 ≤ i → i < 724382 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 723882 500 = true)

theorem icsRange1770 : ∀ i, 724382 ≤ i → i < 724882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 724382 500 = true)

theorem icsSpan245 : ∀ i, 720382 ≤ i → i < 724882 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h720882 : i < 720882
  · exact icsRange1762 i (by omega) h720882
  by_cases h721382 : i < 721382
  · exact icsRange1763 i (by omega) h721382
  by_cases h721882 : i < 721882
  · exact icsRange1764 i (by omega) h721882
  by_cases h722382 : i < 722382
  · exact icsRange1765 i (by omega) h722382
  by_cases h722882 : i < 722882
  · exact icsRange1766 i (by omega) h722882
  by_cases h723382 : i < 723382
  · exact icsRange1767 i (by omega) h723382
  by_cases h723882 : i < 723882
  · exact icsRange1768 i (by omega) h723882
  by_cases h724382 : i < 724382
  · exact icsRange1769 i (by omega) h724382
  exact icsRange1770 i (by omega) (by omega)

end Ant
