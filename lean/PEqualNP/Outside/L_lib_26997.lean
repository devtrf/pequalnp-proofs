import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26997 : (let N : List (List ℕ) := [[3, 5, 6], [0, 5, 8], [0, 3, 4], [4, 6, 7], [1, 7], [6, 8], [7, 9], [1, 10], [2, 9], [2, 10], [1, 2]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  decide +kernel
