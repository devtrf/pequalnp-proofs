import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24615 : (∀ r : ℕ, 3 ≤ r →
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed r false rules = true ∧ rules.length ≤ 12 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ k : ℕ, rules.length * n ^ r ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r m rules) ∧
      (PEqualNP.UniformTemplate.answer n r m rules = true ↔
        ∀ S : ℕ → Bool, (∃ u : ℕ, u < n ∧ S u = true) →
          (∀ u v : ℕ, u < n → v < n → S u = true → PEqualNP.UniformTemplate.adj m u v = true → S v = true) →
          ∀ v : ℕ, v < n → S v = true)) := by
  decide +kernel
