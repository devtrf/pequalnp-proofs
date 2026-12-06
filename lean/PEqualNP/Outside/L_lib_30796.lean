import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_30796 : (let N : List (List ℕ) := [[1, 2], [2, 13], [3, 4], [4, 5], [5, 6], [6, 7], [7, 15], [8, 9], [9, 16], [10, 17], [11, 12], [0, 12], [0, 1], [2, 14], [2, 3], [7, 8], [9, 10], [10, 11]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
