import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28210 : (let N : List (List ℕ) := [[2, 6, 10, 14], [2, 3, 4, 5], [3, 6, 7], [4, 7, 8], [5, 8, 9], [0, 9], [7, 10, 11], [8, 11, 12], [9, 12, 13], [0, 13], [11, 14, 15], [12, 15, 16], [13, 16, 17], [0, 17], [1, 15], [1, 16], [1, 17], [0, 1, 2, 11, 16]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  decide +kernel
