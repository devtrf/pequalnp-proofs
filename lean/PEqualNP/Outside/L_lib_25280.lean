import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25280 : (∀ n k : ℕ, 1 ≤ n →
  (((Finset.univ.filter fun c : Fin n → Fin k => ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v).card : ℕ) : ℤ) =
  ((k : ℤ) - 1) ^ n + (-1) ^ n * ((k : ℤ) - 1)) := by
  decide +kernel
