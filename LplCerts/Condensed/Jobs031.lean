import LplCerts.Condensed.Data

/-! Pair checks of the certificate `LplCerts.Condensed` (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem cd8J372 : cd8C.jobOK cd8Hint 7 0 0 3 2599 50 45879 = true := by decide +kernel
theorem cd8J373 : cd8C.jobOK cd8Hint 7 0 0 3 2649 50 46029 = true := by decide +kernel
theorem cd8J374 : cd8C.jobOK cd8Hint 7 0 0 3 2699 50 46179 = true := by decide +kernel
theorem cd8J375 : cd8C.jobOK cd8Hint 7 0 0 3 2749 50 46329 = true := by decide +kernel
theorem cd8J376 : cd8C.jobOK cd8Hint 7 0 0 3 2799 50 46479 = true := by decide +kernel
theorem cd8J377 : cd8C.jobOK cd8Hint 7 0 0 3 2849 44 46629 = true := by decide +kernel
theorem cd8N_id_0 : cd8C.noneIn (fA ⇒ fA) 0 9 = true := by decide +kernel
theorem idTerm_concl : idTerm.concl = some (fA ⇒ fA) := by decide +kernel
theorem cd8N_negImpAny_0 : cd8C.noneIn ((∼fA) ⇒ (fA ⇒ fB)) 0 21 = true := by decide +kernel
theorem negImpAnyTerm_concl : negImpAnyTerm.concl = some ((∼fA) ⇒ (fA ⇒ fB)) := by decide +kernel
theorem cd8N_syllogism_0 : cd8C.noneIn ((fA ⇒ fB) ⇒ ((fB ⇒ fC) ⇒ (fA ⇒ fC))) 0 400 = true := by decide +kernel
theorem cd8N_syllogism_1 : cd8C.noneIn ((fA ⇒ fB) ⇒ ((fB ⇒ fC) ⇒ (fA ⇒ fC))) 400 400 = true := by decide +kernel

end Ant
