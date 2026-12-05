import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24645 : (∀ (r : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r o A = true → PEqualNP.UniformTemplate.WellFormed r o B = true →
  ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧ C.length ≤ 441 * A.length * B.length ∧
    ∀ n m : ℕ, 1 ≤ n → PEqualNP.UniformTemplate.answer n r m C = (PEqualNP.UniformTemplate.answer n r m A && PEqualNP.UniformTemplate.answer n r m B)) := by
  decide +kernel
