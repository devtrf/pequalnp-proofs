import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26524 : (let N : List (List ℕ) := [[1, 4], [3, 4], [1, 3], [0, 2], [0, 2]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
