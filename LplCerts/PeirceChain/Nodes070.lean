import LplCerts.PeirceChain.Data

/-! Node checks 178507–184506 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange467 : ∀ i, 178507 ≤ i → i < 179007 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 178507 500 = true)

theorem pchRange468 : ∀ i, 179007 ≤ i → i < 179507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 179007 500 = true)

theorem pchRange469 : ∀ i, 179507 ≤ i → i < 180007 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 179507 500 = true)

theorem pchRange470 : ∀ i, 180007 ≤ i → i < 180507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 180007 500 = true)

theorem pchRange471 : ∀ i, 180507 ≤ i → i < 181007 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 180507 500 = true)

theorem pchRange472 : ∀ i, 181007 ≤ i → i < 181507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 181007 500 = true)

theorem pchRange473 : ∀ i, 181507 ≤ i → i < 182007 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 181507 500 = true)

theorem pchRange474 : ∀ i, 182007 ≤ i → i < 182507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 182007 500 = true)

theorem pchRange475 : ∀ i, 182507 ≤ i → i < 183007 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 182507 500 = true)

theorem pchRange476 : ∀ i, 183007 ≤ i → i < 183507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 183007 500 = true)

theorem pchRange477 : ∀ i, 183507 ≤ i → i < 184007 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 183507 500 = true)

theorem pchRange478 : ∀ i, 184007 ≤ i → i < 184507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 184007 500 = true)

theorem pchSpan70 : ∀ i, 178507 ≤ i → i < 184507 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  by_cases h179007 : i < 179007
  · exact pchRange467 i (by omega) h179007
  by_cases h179507 : i < 179507
  · exact pchRange468 i (by omega) h179507
  by_cases h180007 : i < 180007
  · exact pchRange469 i (by omega) h180007
  by_cases h180507 : i < 180507
  · exact pchRange470 i (by omega) h180507
  by_cases h181007 : i < 181007
  · exact pchRange471 i (by omega) h181007
  by_cases h181507 : i < 181507
  · exact pchRange472 i (by omega) h181507
  by_cases h182007 : i < 182007
  · exact pchRange473 i (by omega) h182007
  by_cases h182507 : i < 182507
  · exact pchRange474 i (by omega) h182507
  by_cases h183007 : i < 183007
  · exact pchRange475 i (by omega) h183007
  by_cases h183507 : i < 183507
  · exact pchRange476 i (by omega) h183507
  by_cases h184007 : i < 184007
  · exact pchRange477 i (by omega) h184007
  exact pchRange478 i (by omega) (by omega)

end Ant
