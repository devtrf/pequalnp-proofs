import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26726 : (let N : List (List ℕ) := [[1, 2, 3], [0, 2, 5], [0, 1], [1, 4], [1, 2], [2, 6], [0, 2]]
¬ (∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  decide +kernel
