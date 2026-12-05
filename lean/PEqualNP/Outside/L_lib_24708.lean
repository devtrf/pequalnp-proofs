import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24708 : (∀ (n m u v : ℕ),
  PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m v u ∧
  PEqualNP.UniformTemplate.adj m u u = false ∧
  (u < n → v < n → PEqualNP.UniformTemplate.adj (m % 2 ^ (n * (n - 1) / 2)) u v = PEqualNP.UniformTemplate.adj m u v)) := by
  decide +kernel
