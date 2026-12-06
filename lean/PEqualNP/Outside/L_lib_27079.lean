import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27079 : (let N : List (List ℕ) := [[1, 5], [3, 5, 6], [1, 3, 4], [4, 6, 7], [0, 7], [2, 6, 10], [2, 7], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10], [2, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  decide +kernel
