import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24593 : (∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 4 false rules = true ∧ rules.length ≤ 16 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ c → b ≠ d → a ≠ d →
      PEqualNP.UniformTemplate.adj m a b = true → PEqualNP.UniformTemplate.adj m b c = true → PEqualNP.UniformTemplate.adj m c d = true →
      (PEqualNP.UniformTemplate.adj m a c = true ∨ PEqualNP.UniformTemplate.adj m b d = true ∨ PEqualNP.UniformTemplate.adj m a d = true)) →
    PEqualNP.UniformTemplate.answer n 4 m rules = PEqualNP.UniformTemplate.threeCol n m) := by
  decide +kernel
