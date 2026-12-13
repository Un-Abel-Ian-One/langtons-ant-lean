import LplCerts.ImpNegImp.Data

/-! Node checks 90000–95988 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem niiRange180 : ∀ i, 90000 ≤ i → i < 90500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 90000 500 = true)

theorem niiRange181 : ∀ i, 90500 ≤ i → i < 91000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 90500 500 = true)

theorem niiRange182 : ∀ i, 91000 ≤ i → i < 91500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 91000 500 = true)

theorem niiRange183 : ∀ i, 91500 ≤ i → i < 92000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 91500 500 = true)

theorem niiRange184 : ∀ i, 92000 ≤ i → i < 92500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 92000 500 = true)

theorem niiRange185 : ∀ i, 92500 ≤ i → i < 93000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 92500 500 = true)

theorem niiRange186 : ∀ i, 93000 ≤ i → i < 93500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 93000 500 = true)

theorem niiRange187 : ∀ i, 93500 ≤ i → i < 94000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 93500 500 = true)

theorem niiRange188 : ∀ i, 94000 ≤ i → i < 94500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 94000 500 = true)

theorem niiRange189 : ∀ i, 94500 ≤ i → i < 95000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 94500 500 = true)

theorem niiRange190 : ∀ i, 95000 ≤ i → i < 95500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 95000 500 = true)

theorem niiRange191 : ∀ i, 95500 ≤ i → i < 95989 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 95500 489 = true)

theorem niiSpan9 : ∀ i, 90000 ≤ i → i < 95989 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i := by
  intro i h1 h2
  by_cases h90500 : i < 90500
  · exact niiRange180 i (by omega) h90500
  by_cases h91000 : i < 91000
  · exact niiRange181 i (by omega) h91000
  by_cases h91500 : i < 91500
  · exact niiRange182 i (by omega) h91500
  by_cases h92000 : i < 92000
  · exact niiRange183 i (by omega) h92000
  by_cases h92500 : i < 92500
  · exact niiRange184 i (by omega) h92500
  by_cases h93000 : i < 93000
  · exact niiRange185 i (by omega) h93000
  by_cases h93500 : i < 93500
  · exact niiRange186 i (by omega) h93500
  by_cases h94000 : i < 94000
  · exact niiRange187 i (by omega) h94000
  by_cases h94500 : i < 94500
  · exact niiRange188 i (by omega) h94500
  by_cases h95000 : i < 95000
  · exact niiRange189 i (by omega) h95000
  by_cases h95500 : i < 95500
  · exact niiRange190 i (by omega) h95500
  exact niiRange191 i (by omega) (by omega)

end Ant
