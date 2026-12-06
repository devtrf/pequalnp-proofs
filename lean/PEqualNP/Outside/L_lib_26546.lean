import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26546 : (let N : List (List ℕ) := [[1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5, 6], [5, 6, 7], [6, 7, 8], [0, 7, 8], [0, 1, 8], [0, 1, 2]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
