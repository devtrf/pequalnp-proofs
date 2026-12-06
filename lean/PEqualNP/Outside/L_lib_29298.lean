import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29298 : (let N : List (List ℕ) := [[9, 10], [2, 11], [3, 12], [13, 14], [5, 15], [6, 16], [7, 17], [18, 19], [0, 1], [1, 2, 10], [1, 2], [2, 3], [3, 4], [4, 5, 14], [4, 5], [5, 6], [6, 7], [7, 8], [0, 8, 19], [0, 8]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
