import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26892 : (let N : List (List ℕ) := [[3, 4], [0, 3, 6], [0, 3], [0, 4, 5], [0, 1, 2, 3, 5, 6, 7], [0, 4], [0, 2, 3], [0, 1, 2, 3, 4, 5, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  decide +kernel
