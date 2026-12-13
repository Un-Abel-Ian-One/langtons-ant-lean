import LplCerts.ImpNegImp.Data

/-! Node checks 0–9999 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem niiRange0 : ∀ i, 0 ≤ i → i < 500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 0 500 = true)

theorem niiRange1 : ∀ i, 500 ≤ i → i < 1000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 500 500 = true)

theorem niiRange2 : ∀ i, 1000 ≤ i → i < 1500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 1000 500 = true)

theorem niiRange3 : ∀ i, 1500 ≤ i → i < 2000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 1500 500 = true)

theorem niiRange4 : ∀ i, 2000 ≤ i → i < 2500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 2000 500 = true)

theorem niiRange5 : ∀ i, 2500 ≤ i → i < 3000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 2500 500 = true)

theorem niiRange6 : ∀ i, 3000 ≤ i → i < 3500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 3000 500 = true)

theorem niiRange7 : ∀ i, 3500 ≤ i → i < 4000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 3500 500 = true)

theorem niiRange8 : ∀ i, 4000 ≤ i → i < 4500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 4000 500 = true)

theorem niiRange9 : ∀ i, 4500 ≤ i → i < 5000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 4500 500 = true)

theorem niiRange10 : ∀ i, 5000 ≤ i → i < 5500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 5000 500 = true)

theorem niiRange11 : ∀ i, 5500 ≤ i → i < 6000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 5500 500 = true)

theorem niiRange12 : ∀ i, 6000 ≤ i → i < 6500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 6000 500 = true)

theorem niiRange13 : ∀ i, 6500 ≤ i → i < 7000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 6500 500 = true)

theorem niiRange14 : ∀ i, 7000 ≤ i → i < 7500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 7000 500 = true)

theorem niiRange15 : ∀ i, 7500 ≤ i → i < 8000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 7500 500 = true)

theorem niiRange16 : ∀ i, 8000 ≤ i → i < 8500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 8000 500 = true)

theorem niiRange17 : ∀ i, 8500 ≤ i → i < 9000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 8500 500 = true)

theorem niiRange18 : ∀ i, 9000 ≤ i → i < 9500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 9000 500 = true)

theorem niiRange19 : ∀ i, 9500 ≤ i → i < 10000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 9500 500 = true)

theorem niiSpan0 : ∀ i, 0 ≤ i → i < 10000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i := by
  intro i h1 h2
  by_cases h500 : i < 500
  · exact niiRange0 i (by omega) h500
  by_cases h1000 : i < 1000
  · exact niiRange1 i (by omega) h1000
  by_cases h1500 : i < 1500
  · exact niiRange2 i (by omega) h1500
  by_cases h2000 : i < 2000
  · exact niiRange3 i (by omega) h2000
  by_cases h2500 : i < 2500
  · exact niiRange4 i (by omega) h2500
  by_cases h3000 : i < 3000
  · exact niiRange5 i (by omega) h3000
  by_cases h3500 : i < 3500
  · exact niiRange6 i (by omega) h3500
  by_cases h4000 : i < 4000
  · exact niiRange7 i (by omega) h4000
  by_cases h4500 : i < 4500
  · exact niiRange8 i (by omega) h4500
  by_cases h5000 : i < 5000
  · exact niiRange9 i (by omega) h5000
  by_cases h5500 : i < 5500
  · exact niiRange10 i (by omega) h5500
  by_cases h6000 : i < 6000
  · exact niiRange11 i (by omega) h6000
  by_cases h6500 : i < 6500
  · exact niiRange12 i (by omega) h6500
  by_cases h7000 : i < 7000
  · exact niiRange13 i (by omega) h7000
  by_cases h7500 : i < 7500
  · exact niiRange14 i (by omega) h7500
  by_cases h8000 : i < 8000
  · exact niiRange15 i (by omega) h8000
  by_cases h8500 : i < 8500
  · exact niiRange16 i (by omega) h8500
  by_cases h9000 : i < 9000
  · exact niiRange17 i (by omega) h9000
  by_cases h9500 : i < 9500
  · exact niiRange18 i (by omega) h9500
  exact niiRange19 i (by omega) (by omega)

end Ant
