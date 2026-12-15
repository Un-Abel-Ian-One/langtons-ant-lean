import LplCerts.ImpCases.Data

/-! Node checks 141267–147266 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem icsRange529 : ∀ i, 141267 ≤ i → i < 141767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 141267 500 = true)

theorem icsRange530 : ∀ i, 141767 ≤ i → i < 142267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 141767 500 = true)

theorem icsRange531 : ∀ i, 142267 ≤ i → i < 142767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 142267 500 = true)

theorem icsRange532 : ∀ i, 142767 ≤ i → i < 143267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 142767 500 = true)

theorem icsRange533 : ∀ i, 143267 ≤ i → i < 143767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 143267 500 = true)

theorem icsRange534 : ∀ i, 143767 ≤ i → i < 144267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 143767 500 = true)

theorem icsRange535 : ∀ i, 144267 ≤ i → i < 144767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 144267 500 = true)

theorem icsRange536 : ∀ i, 144767 ≤ i → i < 145267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 144767 500 = true)

theorem icsRange537 : ∀ i, 145267 ≤ i → i < 145767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 145267 500 = true)

theorem icsRange538 : ∀ i, 145767 ≤ i → i < 146267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 145767 500 = true)

theorem icsRange539 : ∀ i, 146267 ≤ i → i < 146767 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 146267 500 = true)

theorem icsRange540 : ∀ i, 146767 ≤ i → i < 147267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i)) 146767 500 = true)

theorem icsSpan94 : ∀ i, 141267 ≤ i → i < 147267 →
    SNodeOK icsLook icsLen icsSize icsVal icsMenuIdx icsFind icsFneg i := by
  intro i h1 h2
  by_cases h141767 : i < 141767
  · exact icsRange529 i (by omega) h141767
  by_cases h142267 : i < 142267
  · exact icsRange530 i (by omega) h142267
  by_cases h142767 : i < 142767
  · exact icsRange531 i (by omega) h142767
  by_cases h143267 : i < 143267
  · exact icsRange532 i (by omega) h143267
  by_cases h143767 : i < 143767
  · exact icsRange533 i (by omega) h143767
  by_cases h144267 : i < 144267
  · exact icsRange534 i (by omega) h144267
  by_cases h144767 : i < 144767
  · exact icsRange535 i (by omega) h144767
  by_cases h145267 : i < 145267
  · exact icsRange536 i (by omega) h145267
  by_cases h145767 : i < 145767
  · exact icsRange537 i (by omega) h145767
  by_cases h146267 : i < 146267
  · exact icsRange538 i (by omega) h146267
  by_cases h146767 : i < 146767
  · exact icsRange539 i (by omega) h146767
  exact icsRange540 i (by omega) (by omega)

end Ant
