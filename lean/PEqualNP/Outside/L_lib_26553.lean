import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26553 : (let N : List (List ℕ) := [[3, 6], [0, 6], [0, 3, 4, 5], [4, 7], [1, 5], [1, 2], [1, 7], [1, 2]]
∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
