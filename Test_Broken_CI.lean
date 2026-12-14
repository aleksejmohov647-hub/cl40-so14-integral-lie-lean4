/-
  Test_Broken_CI.lean
  Специально сломанный файл для проверки строгости Lean 4 CI:
  1. Нарушен отступ внутри доказательства (синтаксическая ошибка).
  2. Ложное утверждение `2 + 2 = 5` (математическая ошибка ядра).
-/

namespace BrokenTest

theorem bad_indent : 1 + 1 = 2 := by
  have h : 1 = 1 := rfl
    omega

theorem false_math : 2 + 2 = 5 := by
  decide

end BrokenTest
