import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24561 : (∀ (n m : ℕ), PEqualNP.UniformTemplate.threeCol n m = true →
  ∃ c : Fin n → Fin 3, ∀ u v : Fin n,
    PEqualNP.UniformTemplate.adj m u.val v.val = true → c u ≠ c v) := by
  decide +kernel
