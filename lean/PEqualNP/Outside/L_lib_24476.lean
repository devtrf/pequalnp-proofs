import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24476 : (∀ (n x : ℕ) (p θ : ℝ), 0 < p → p < 1 → 0 ≤ θ → 1 ≤ x →
  (2 / (Real.sqrt p * Real.log (1 / p))) * θ ≤ 1 / 2 →
  ∑ y ∈ Finset.Icc x n, (n.choose y : ℝ) * θ ^ y * p ^ (((n : ℝ) - y) / 2) ≤
    2 * ((2 / (Real.sqrt p * Real.log (1 / p))) * θ) ^ x) := by
  decide +kernel
