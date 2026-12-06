import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28207 : (let N : List (List ℕ) := [[2, 7, 12], [2, 3, 4, 5, 6], [3, 7, 8], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [1, 13], [1, 14], [1, 15], [1, 16], [0, 1, 8, 13, 14]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  decide +kernel
