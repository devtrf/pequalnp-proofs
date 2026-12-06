import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28169 : (let N : List (List ℕ) := [[1, 6], [2, 3], [3, 8], [4, 10], [5, 10], [0, 7], [7, 12], [1, 8], [9, 14], [3, 10], [11, 16], [5, 6], [13, 18], [7, 14], [15, 20], [9, 16], [17, 22], [11, 12], [19, 20], [13, 20], [21, 22], [15, 22], [0, 23], [17, 18]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  decide +kernel
