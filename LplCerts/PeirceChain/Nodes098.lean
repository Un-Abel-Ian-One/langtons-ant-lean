import LplCerts.PeirceChain.Data

/-! Node checks 298859–299229 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pchRange708 : ∀ i, 298859 ≤ i → i < 299230 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i)) 298859 371 = true)

theorem pchSpan98 : ∀ i, 298859 ≤ i → i < 299230 →
    SNodeOK pchLook pchLen pchSize pchVal pchMenuIdx pchFind pchFneg i := by
  intro i h1 h2
  exact pchRange708 i (by omega) (by omega)

end Ant
