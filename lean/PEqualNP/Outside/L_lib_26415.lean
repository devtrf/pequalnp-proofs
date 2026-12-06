import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26415 : (let N : List (List ℕ) := [[2, 4, 5], [2, 3], [3, 4], [0, 5], [1, 5], [0, 6], [1, 2]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
