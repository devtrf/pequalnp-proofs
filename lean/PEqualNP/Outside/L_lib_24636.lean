import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24636 : (∃ K : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 2 true K = true ∧ K.length ≤ 24 ∧
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m K k (K.map fun _ => 0)) K.length =
      PEqualNP.UniformTemplate.maskOf (n ^ 2) (fun t => decide (PEqualNP.UniformTemplate.dig n t 1 ≤ (k - 1) % n))) := by
  decide +kernel
