import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24658 : (∀ n m : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 1 3, PEqualNP.UniformTemplate.Rule.ex 1 4, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 3 7, PEqualNP.UniformTemplate.Rule.ex 2 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 2 11, PEqualNP.UniformTemplate.Rule.and 10 12, PEqualNP.UniformTemplate.Rule.and 1 13, PEqualNP.UniformTemplate.Rule.ex 1 14, PEqualNP.UniformTemplate.Rule.and 6 15, PEqualNP.UniformTemplate.Rule.and 7 16, PEqualNP.UniformTemplate.Rule.ex 2 17, PEqualNP.UniformTemplate.Rule.and 10 18, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.not 20]
  let lead : ℕ → Prop := fun x => ∀ u : ℕ, u < x → PEqualNP.UniformTemplate.adj m u x = true
  PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  (∀ k : ℕ, 1 ≤ k → (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)) 21 = 2 ^ (n ^ 2) - 1 ↔ ¬ ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < n ∧ lead a ∧ lead b ∧ lead c ∧ lead d)) ∧
  (PEqualNP.UniformTemplate.answer n 2 m T = true ↔ ¬ ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < n ∧ lead a ∧ lead b ∧ lead c ∧ lead d)) := by
  decide +kernel
