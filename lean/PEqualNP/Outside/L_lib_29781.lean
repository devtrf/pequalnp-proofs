import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29781 : (let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [0, 6], [13, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 1, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
