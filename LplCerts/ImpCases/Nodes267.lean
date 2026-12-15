import LplCerts.ImpCases.Data

/-! Node checks 814760–819259 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange1951 : ∀ i, 814760 ≤ i → i < 815260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 814760 500 = true)

theorem icsRange1952 : ∀ i, 815260 ≤ i → i < 815760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 815260 500 = true)

theorem icsRange1953 : ∀ i, 815760 ≤ i → i < 816260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 815760 500 = true)

theorem icsRange1954 : ∀ i, 816260 ≤ i → i < 816760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 816260 500 = true)

theorem icsRange1955 : ∀ i, 816760 ≤ i → i < 817260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 816760 500 = true)

theorem icsRange1956 : ∀ i, 817260 ≤ i → i < 817760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 817260 500 = true)

theorem icsRange1957 : ∀ i, 817760 ≤ i → i < 818260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 817760 500 = true)

theorem icsRange1958 : ∀ i, 818260 ≤ i → i < 818760 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 818260 500 = true)

theorem icsRange1959 : ∀ i, 818760 ≤ i → i < 819260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 818760 500 = true)

theorem icsSpan267 : ∀ i, 814760 ≤ i → i < 819260 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h815260 : i < 815260
  · exact icsRange1951 i (by omega) h815260
  by_cases h815760 : i < 815760
  · exact icsRange1952 i (by omega) h815760
  by_cases h816260 : i < 816260
  · exact icsRange1953 i (by omega) h816260
  by_cases h816760 : i < 816760
  · exact icsRange1954 i (by omega) h816760
  by_cases h817260 : i < 817260
  · exact icsRange1955 i (by omega) h817260
  by_cases h817760 : i < 817760
  · exact icsRange1956 i (by omega) h817760
  by_cases h818260 : i < 818260
  · exact icsRange1957 i (by omega) h818260
  by_cases h818760 : i < 818760
  · exact icsRange1958 i (by omega) h818760
  exact icsRange1959 i (by omega) (by omega)

end Ant
