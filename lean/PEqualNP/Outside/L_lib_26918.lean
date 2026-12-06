import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26918 : (let N : List (List ℕ) := [[2, 6], [2, 3], [3, 4], [0, 2], [0, 5], [3, 7], [1, 5], [1, 2]]
¬ (∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  decide +kernel
