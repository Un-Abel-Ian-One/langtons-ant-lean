import LplCerts.ImpCases.Data

/-! Node checks 784260–788759 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1890 : ∀ i, 784260 ≤ i → i < 784760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 784260 500 = true)

theorem icsRange1891 : ∀ i, 784760 ≤ i → i < 785260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 784760 500 = true)

theorem icsRange1892 : ∀ i, 785260 ≤ i → i < 785760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 785260 500 = true)

theorem icsRange1893 : ∀ i, 785760 ≤ i → i < 786260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 785760 500 = true)

theorem icsRange1894 : ∀ i, 786260 ≤ i → i < 786760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 786260 500 = true)

theorem icsRange1895 : ∀ i, 786760 ≤ i → i < 787260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 786760 500 = true)

theorem icsRange1896 : ∀ i, 787260 ≤ i → i < 787760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 787260 500 = true)

theorem icsRange1897 : ∀ i, 787760 ≤ i → i < 788260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 787760 500 = true)

theorem icsRange1898 : ∀ i, 788260 ≤ i → i < 788760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 788260 500 = true)

theorem icsSpan260 : ∀ i, 784260 ≤ i → i < 788760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h784760 : i < 784760
  · exact icsRange1890 i (by omega) h784760
  by_cases h785260 : i < 785260
  · exact icsRange1891 i (by omega) h785260
  by_cases h785760 : i < 785760
  · exact icsRange1892 i (by omega) h785760
  by_cases h786260 : i < 786260
  · exact icsRange1893 i (by omega) h786260
  by_cases h786760 : i < 786760
  · exact icsRange1894 i (by omega) h786760
  by_cases h787260 : i < 787260
  · exact icsRange1895 i (by omega) h787260
  by_cases h787760 : i < 787760
  · exact icsRange1896 i (by omega) h787760
  by_cases h788260 : i < 788260
  · exact icsRange1897 i (by omega) h788260
  exact icsRange1898 i (by omega) (by omega)

end Ant
