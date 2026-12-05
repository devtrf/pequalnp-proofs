import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24661 : (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 17 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 16 34]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
    PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 35) t = true ↔
      P (PEqualNP.UniformTemplate.dig n t 1) ∧ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → ¬ P u)) := by
  decide +kernel
