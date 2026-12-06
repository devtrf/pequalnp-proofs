import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26629 : (let N : List (List ℕ) := [[1, 3], [2, 3], [0, 5], [4, 5], [1, 2], [0, 1, 3, 4]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  decide +kernel
