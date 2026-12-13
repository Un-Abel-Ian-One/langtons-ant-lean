import LplCerts.Contrapose.Data

/-! Node checks 90000–95109 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem ctpRange180 : ∀ i, 90000 ≤ i → i < 90500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 90000 500 = true)

theorem ctpRange181 : ∀ i, 90500 ≤ i → i < 91000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 90500 500 = true)

theorem ctpRange182 : ∀ i, 91000 ≤ i → i < 91500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 91000 500 = true)

theorem ctpRange183 : ∀ i, 91500 ≤ i → i < 92000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 91500 500 = true)

theorem ctpRange184 : ∀ i, 92000 ≤ i → i < 92500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 92000 500 = true)

theorem ctpRange185 : ∀ i, 92500 ≤ i → i < 93000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 92500 500 = true)

theorem ctpRange186 : ∀ i, 93000 ≤ i → i < 93500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 93000 500 = true)

theorem ctpRange187 : ∀ i, 93500 ≤ i → i < 94000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 93500 500 = true)

theorem ctpRange188 : ∀ i, 94000 ≤ i → i < 94500 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 94000 500 = true)

theorem ctpRange189 : ∀ i, 94500 ≤ i → i < 95000 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 94500 500 = true)

theorem ctpRange190 : ∀ i, 95000 ≤ i → i < 95110 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i)) 95000 110 = true)

theorem ctpSpan9 : ∀ i, 90000 ≤ i → i < 95110 →
    SNodeOK ctpLook ctpLen ctpSize ctpVal ctpMenuIdx ctpFind ctpFneg i := by
  intro i h1 h2
  by_cases h90500 : i < 90500
  · exact ctpRange180 i (by omega) h90500
  by_cases h91000 : i < 91000
  · exact ctpRange181 i (by omega) h91000
  by_cases h91500 : i < 91500
  · exact ctpRange182 i (by omega) h91500
  by_cases h92000 : i < 92000
  · exact ctpRange183 i (by omega) h92000
  by_cases h92500 : i < 92500
  · exact ctpRange184 i (by omega) h92500
  by_cases h93000 : i < 93000
  · exact ctpRange185 i (by omega) h93000
  by_cases h93500 : i < 93500
  · exact ctpRange186 i (by omega) h93500
  by_cases h94000 : i < 94000
  · exact ctpRange187 i (by omega) h94000
  by_cases h94500 : i < 94500
  · exact ctpRange188 i (by omega) h94500
  by_cases h95000 : i < 95000
  · exact ctpRange189 i (by omega) h95000
  exact ctpRange190 i (by omega) (by omega)

end Ant
