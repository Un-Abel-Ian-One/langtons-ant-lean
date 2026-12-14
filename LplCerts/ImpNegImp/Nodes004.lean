import LplCerts.ImpNegImp.Data

/-! Node checks 40000–47406 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem niiRange80 : ∀ i, 40000 ≤ i → i < 40500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 40000 500 = true)

theorem niiRange81 : ∀ i, 40500 ≤ i → i < 41000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 40500 500 = true)

theorem niiRange82 : ∀ i, 41000 ≤ i → i < 41500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 41000 500 = true)

theorem niiRange83 : ∀ i, 41500 ≤ i → i < 42000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 41500 500 = true)

theorem niiRange84 : ∀ i, 42000 ≤ i → i < 42500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 42000 500 = true)

theorem niiRange85 : ∀ i, 42500 ≤ i → i < 43000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 42500 500 = true)

theorem niiRange86 : ∀ i, 43000 ≤ i → i < 43500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 43000 500 = true)

theorem niiRange87 : ∀ i, 43500 ≤ i → i < 44000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 43500 500 = true)

theorem niiRange88 : ∀ i, 44000 ≤ i → i < 44500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 44000 500 = true)

theorem niiRange89 : ∀ i, 44500 ≤ i → i < 45000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 44500 500 = true)

theorem niiRange90 : ∀ i, 45000 ≤ i → i < 45500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 45000 500 = true)

theorem niiRange91 : ∀ i, 45500 ≤ i → i < 46000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 45500 500 = true)

theorem niiRange92 : ∀ i, 46000 ≤ i → i < 46500 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 46000 500 = true)

theorem niiRange93 : ∀ i, 46500 ≤ i → i < 47000 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 46500 500 = true)

theorem niiRange94 : ∀ i, 47000 ≤ i → i < 47407 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i)) 47000 407 = true)

theorem niiSpan4 : ∀ i, 40000 ≤ i → i < 47407 →
    SNodeOK niiLook niiLen niiSize niiVal niiMenuIdx niiFind niiFneg i := by
  intro i h1 h2
  by_cases h40500 : i < 40500
  · exact niiRange80 i (by omega) h40500
  by_cases h41000 : i < 41000
  · exact niiRange81 i (by omega) h41000
  by_cases h41500 : i < 41500
  · exact niiRange82 i (by omega) h41500
  by_cases h42000 : i < 42000
  · exact niiRange83 i (by omega) h42000
  by_cases h42500 : i < 42500
  · exact niiRange84 i (by omega) h42500
  by_cases h43000 : i < 43000
  · exact niiRange85 i (by omega) h43000
  by_cases h43500 : i < 43500
  · exact niiRange86 i (by omega) h43500
  by_cases h44000 : i < 44000
  · exact niiRange87 i (by omega) h44000
  by_cases h44500 : i < 44500
  · exact niiRange88 i (by omega) h44500
  by_cases h45000 : i < 45000
  · exact niiRange89 i (by omega) h45000
  by_cases h45500 : i < 45500
  · exact niiRange90 i (by omega) h45500
  by_cases h46000 : i < 46000
  · exact niiRange91 i (by omega) h46000
  by_cases h46500 : i < 46500
  · exact niiRange92 i (by omega) h46500
  by_cases h47000 : i < 47000
  · exact niiRange93 i (by omega) h47000
  exact niiRange94 i (by omega) (by omega)

end Ant
