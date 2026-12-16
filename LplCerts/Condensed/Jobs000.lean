import LplCerts.Condensed.Data

/-! Pair checks of the certificate `LplCerts.Condensed` (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem cd8J0 : cd8C.jobOK cd8Hint 0 0 0 3 0 3 0 = true := by decide +kernel
theorem cd8J1 : cd8C.jobOK cd8Hint 0 1 3 6 0 3 9 = true := by decide +kernel
theorem cd8J2 : cd8C.jobOK cd8Hint 0 2 9 12 0 3 27 = true := by decide +kernel
theorem cd8J3 : cd8C.jobOK cd8Hint 0 3 21 38 0 3 63 = true := by decide +kernel
theorem cd8J4 : cd8C.jobOK cd8Hint 0 4 59 89 0 1 177 = true := by decide +kernel
theorem cd8J5 : cd8C.jobOK cd8Hint 0 4 59 89 1 1 266 = true := by decide +kernel
theorem cd8J6 : cd8C.jobOK cd8Hint 0 4 59 89 2 1 355 = true := by decide +kernel
theorem cd8J7 : cd8C.jobOK cd8Hint 0 5 148 150 0 1 444 = true := by decide +kernel
theorem cd8J8 : cd8C.jobOK cd8Hint 0 5 298 79 0 1 594 = true := by decide +kernel
theorem cd8J9 : cd8C.jobOK cd8Hint 0 5 148 150 1 1 673 = true := by decide +kernel
theorem cd8J10 : cd8C.jobOK cd8Hint 0 5 298 79 1 1 823 = true := by decide +kernel
theorem cd8J11 : cd8C.jobOK cd8Hint 0 5 148 150 2 1 902 = true := by decide +kernel

end Ant
