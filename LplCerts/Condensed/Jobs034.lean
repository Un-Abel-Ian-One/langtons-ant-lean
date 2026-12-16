import LplCerts.Condensed.Data

/-! Pair checks of the certificate `LplCerts.Condensed` (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem cd8N_dnIntro_13 : cd8C.noneIn (fA ⇒ (∼(∼fA))) 5200 400 = true := by decide +kernel
theorem cd8N_dnIntro_14 : cd8C.noneIn (fA ⇒ (∼(∼fA))) 5600 400 = true := by decide +kernel
theorem cd8N_dnIntro_15 : cd8C.noneIn (fA ⇒ (∼(∼fA))) 6000 400 = true := by decide +kernel
theorem cd8N_dnIntro_16 : cd8C.noneIn (fA ⇒ (∼(∼fA))) 6400 400 = true := by decide +kernel
theorem cd8N_dnIntro_17 : cd8C.noneIn (fA ⇒ (∼(∼fA))) 6800 400 = true := by decide +kernel
theorem cd8N_dnIntro_18 : cd8C.noneIn (fA ⇒ (∼(∼fA))) 7200 400 = true := by decide +kernel
theorem cd8N_dnIntro_19 : cd8C.noneIn (fA ⇒ (∼(∼fA))) 7600 400 = true := by decide +kernel
theorem cd8N_dnIntro_20 : cd8C.noneIn (fA ⇒ (∼(∼fA))) 8000 114 = true := by decide +kernel
theorem dnIntroTerm_concl : dnIntroTerm.concl = some (fA ⇒ (∼(∼fA))) := by decide +kernel
theorem cd8N_clavius_0 : cd8C.noneIn (((∼fA) ⇒ fA) ⇒ fA) 0 400 = true := by decide +kernel
theorem cd8N_clavius_1 : cd8C.noneIn (((∼fA) ⇒ fA) ⇒ fA) 400 400 = true := by decide +kernel
theorem cd8N_clavius_2 : cd8C.noneIn (((∼fA) ⇒ fA) ⇒ fA) 800 400 = true := by decide +kernel

end Ant
