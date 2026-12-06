import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29459 : (let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 15], [5, 17], [6, 7], [7, 8], [0, 8], [0, 1], [1, 10], [1, 2], [2, 12], [2, 3], [3, 14], [3, 4], [4, 16], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
