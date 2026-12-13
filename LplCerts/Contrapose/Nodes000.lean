import LplCerts.Contrapose.Data

/-! Node checks 0–9999 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem ctpRange0 : ∀ i, 0 ≤ i → i < 500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 0 500 = true)

theorem ctpRange1 : ∀ i, 500 ≤ i → i < 1000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 500 500 = true)

theorem ctpRange2 : ∀ i, 1000 ≤ i → i < 1500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 1000 500 = true)

theorem ctpRange3 : ∀ i, 1500 ≤ i → i < 2000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 1500 500 = true)

theorem ctpRange4 : ∀ i, 2000 ≤ i → i < 2500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 2000 500 = true)

theorem ctpRange5 : ∀ i, 2500 ≤ i → i < 3000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 2500 500 = true)

theorem ctpRange6 : ∀ i, 3000 ≤ i → i < 3500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 3000 500 = true)

theorem ctpRange7 : ∀ i, 3500 ≤ i → i < 4000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 3500 500 = true)

theorem ctpRange8 : ∀ i, 4000 ≤ i → i < 4500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 4000 500 = true)

theorem ctpRange9 : ∀ i, 4500 ≤ i → i < 5000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 4500 500 = true)

theorem ctpRange10 : ∀ i, 5000 ≤ i → i < 5500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 5000 500 = true)

theorem ctpRange11 : ∀ i, 5500 ≤ i → i < 6000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 5500 500 = true)

theorem ctpRange12 : ∀ i, 6000 ≤ i → i < 6500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 6000 500 = true)

theorem ctpRange13 : ∀ i, 6500 ≤ i → i < 7000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 6500 500 = true)

theorem ctpRange14 : ∀ i, 7000 ≤ i → i < 7500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 7000 500 = true)

theorem ctpRange15 : ∀ i, 7500 ≤ i → i < 8000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 7500 500 = true)

theorem ctpRange16 : ∀ i, 8000 ≤ i → i < 8500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 8000 500 = true)

theorem ctpRange17 : ∀ i, 8500 ≤ i → i < 9000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 8500 500 = true)

theorem ctpRange18 : ∀ i, 9000 ≤ i → i < 9500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 9000 500 = true)

theorem ctpRange19 : ∀ i, 9500 ≤ i → i < 10000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 9500 500 = true)

theorem ctpSpan0 : ∀ i, 0 ≤ i → i < 10000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i := by
  intro i h1 h2
  by_cases h500 : i < 500
  · exact ctpRange0 i (by omega) h500
  by_cases h1000 : i < 1000
  · exact ctpRange1 i (by omega) h1000
  by_cases h1500 : i < 1500
  · exact ctpRange2 i (by omega) h1500
  by_cases h2000 : i < 2000
  · exact ctpRange3 i (by omega) h2000
  by_cases h2500 : i < 2500
  · exact ctpRange4 i (by omega) h2500
  by_cases h3000 : i < 3000
  · exact ctpRange5 i (by omega) h3000
  by_cases h3500 : i < 3500
  · exact ctpRange6 i (by omega) h3500
  by_cases h4000 : i < 4000
  · exact ctpRange7 i (by omega) h4000
  by_cases h4500 : i < 4500
  · exact ctpRange8 i (by omega) h4500
  by_cases h5000 : i < 5000
  · exact ctpRange9 i (by omega) h5000
  by_cases h5500 : i < 5500
  · exact ctpRange10 i (by omega) h5500
  by_cases h6000 : i < 6000
  · exact ctpRange11 i (by omega) h6000
  by_cases h6500 : i < 6500
  · exact ctpRange12 i (by omega) h6500
  by_cases h7000 : i < 7000
  · exact ctpRange13 i (by omega) h7000
  by_cases h7500 : i < 7500
  · exact ctpRange14 i (by omega) h7500
  by_cases h8000 : i < 8000
  · exact ctpRange15 i (by omega) h8000
  by_cases h8500 : i < 8500
  · exact ctpRange16 i (by omega) h8500
  by_cases h9000 : i < 9000
  · exact ctpRange17 i (by omega) h9000
  by_cases h9500 : i < 9500
  · exact ctpRange18 i (by omega) h9500
  exact ctpRange19 i (by omega) (by omega)

end Ant
