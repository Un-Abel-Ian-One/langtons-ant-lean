import LplCerts.Condensed.Data

/-! Pair checks of the certificate `LplCerts.Condensed` (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem cd8N_clavius_15 : cd8C.noneIn (((∼fA) ⇒ fA) ⇒ fA) 6000 400 = true := by decide +kernel
theorem cd8N_clavius_16 : cd8C.noneIn (((∼fA) ⇒ fA) ⇒ fA) 6400 400 = true := by decide +kernel
theorem cd8N_clavius_17 : cd8C.noneIn (((∼fA) ⇒ fA) ⇒ fA) 6800 400 = true := by decide +kernel
theorem cd8N_clavius_18 : cd8C.noneIn (((∼fA) ⇒ fA) ⇒ fA) 7200 400 = true := by decide +kernel
theorem cd8N_clavius_19 : cd8C.noneIn (((∼fA) ⇒ fA) ⇒ fA) 7600 400 = true := by decide +kernel
theorem cd8N_clavius_20 : cd8C.noneIn (((∼fA) ⇒ fA) ⇒ fA) 8000 114 = true := by decide +kernel
theorem claviusTerm_concl : claviusTerm.concl = some (((∼fA) ⇒ fA) ⇒ fA) := by decide +kernel

end Ant
