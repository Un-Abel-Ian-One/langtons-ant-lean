import LplCerts.Condensed.Data

/-! Pair checks of the certificate `LplCerts.Condensed` (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem cd8N_syllogism_2 : cd8C.noneIn ((fA ⇒ fB) ⇒ ((fB ⇒ fC) ⇒ (fA ⇒ fC))) 800 249 = true := by decide +kernel
theorem syllogismTerm_concl : syllogismTerm.concl = some ((fA ⇒ fB) ⇒ ((fB ⇒ fC) ⇒ (fA ⇒ fC))) := by decide +kernel
theorem cd8N_dnElim_0 : cd8C.noneIn ((∼(∼fA)) ⇒ fA) 0 400 = true := by decide +kernel
theorem cd8N_dnElim_1 : cd8C.noneIn ((∼(∼fA)) ⇒ fA) 400 400 = true := by decide +kernel
theorem cd8N_dnElim_2 : cd8C.noneIn ((∼(∼fA)) ⇒ fA) 800 400 = true := by decide +kernel
theorem cd8N_dnElim_3 : cd8C.noneIn ((∼(∼fA)) ⇒ fA) 1200 400 = true := by decide +kernel
theorem cd8N_dnElim_4 : cd8C.noneIn ((∼(∼fA)) ⇒ fA) 1600 400 = true := by decide +kernel
theorem cd8N_dnElim_5 : cd8C.noneIn ((∼(∼fA)) ⇒ fA) 2000 400 = true := by decide +kernel
theorem cd8N_dnElim_6 : cd8C.noneIn ((∼(∼fA)) ⇒ fA) 2400 400 = true := by decide +kernel
theorem cd8N_dnElim_7 : cd8C.noneIn ((∼(∼fA)) ⇒ fA) 2800 93 = true := by decide +kernel
theorem dnElimTerm_concl : dnElimTerm.concl = some ((∼(∼fA)) ⇒ fA) := by decide +kernel
theorem cd8N_dnIntro_0 : cd8C.noneIn (fA ⇒ (∼(∼fA))) 0 400 = true := by decide +kernel

end Ant
