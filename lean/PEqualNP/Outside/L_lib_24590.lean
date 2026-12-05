import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24590 : (∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 96 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧
      ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w →
        PEqualNP.UniformTemplate.adj m v u = true → PEqualNP.UniformTemplate.adj m v w = true → p v < p u → p v < p w →
        PEqualNP.UniformTemplate.adj m u w = true) →
    PEqualNP.UniformTemplate.answer n 3 m rules = PEqualNP.UniformTemplate.threeCol n m) := by
  decide +kernel
