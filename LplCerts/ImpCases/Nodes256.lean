import LplCerts.ImpCases.Data

/-! Node checks 767760–772259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1857 : ∀ i, 767760 ≤ i → i < 768260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 767760 500 = true)

theorem icsRange1858 : ∀ i, 768260 ≤ i → i < 768760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 768260 500 = true)

theorem icsRange1859 : ∀ i, 768760 ≤ i → i < 769260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 768760 500 = true)

theorem icsRange1860 : ∀ i, 769260 ≤ i → i < 769760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 769260 500 = true)

theorem icsRange1861 : ∀ i, 769760 ≤ i → i < 770260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 769760 500 = true)

theorem icsRange1862 : ∀ i, 770260 ≤ i → i < 770760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 770260 500 = true)

theorem icsRange1863 : ∀ i, 770760 ≤ i → i < 771260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 770760 500 = true)

theorem icsRange1864 : ∀ i, 771260 ≤ i → i < 771760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 771260 500 = true)

theorem icsRange1865 : ∀ i, 771760 ≤ i → i < 772260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 771760 500 = true)

theorem icsSpan256 : ∀ i, 767760 ≤ i → i < 772260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h768260 : i < 768260
  · exact icsRange1857 i (by omega) h768260
  by_cases h768760 : i < 768760
  · exact icsRange1858 i (by omega) h768760
  by_cases h769260 : i < 769260
  · exact icsRange1859 i (by omega) h769260
  by_cases h769760 : i < 769760
  · exact icsRange1860 i (by omega) h769760
  by_cases h770260 : i < 770260
  · exact icsRange1861 i (by omega) h770260
  by_cases h770760 : i < 770760
  · exact icsRange1862 i (by omega) h770760
  by_cases h771260 : i < 771260
  · exact icsRange1863 i (by omega) h771260
  by_cases h771760 : i < 771760
  · exact icsRange1864 i (by omega) h771760
  exact icsRange1865 i (by omega) (by omega)

end Ant
