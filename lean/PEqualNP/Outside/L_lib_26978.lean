import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26978 : (let N : List (List ℕ) := [[1, 7], [2, 7], [4, 8], [2, 4], [5, 9], [6, 10], [0, 11], [3, 8], [3, 9], [3, 10], [3, 11], [0, 3]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  decide +kernel
