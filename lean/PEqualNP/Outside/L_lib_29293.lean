import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29293 : (let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [16, 17], [7, 8], [8, 18], [9, 10], [10, 19], [0, 20], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7, 17], [6, 7], [8, 9], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
