import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24703 : (∀ (n r m : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ),
  (∀ i : ℕ, PEqualNP.UniformTemplate.getRel prv i < 2 ^ (n ^ r)) →
  ∀ i : ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m rules prv) i < 2 ^ (n ^ r)) := by
  decide +kernel
