import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_30177 : (let N : List (List ℕ) := [[1, 7], [2, 12], [3, 13], [4, 14], [5, 6], [6, 10], [0, 1], [1, 9], [3, 4], [2, 11], [0, 6], [1, 2], [2, 3], [3, 8], [4, 15], [4, 5]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
