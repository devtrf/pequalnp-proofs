import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29419 : (let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 14], [5, 6], [6, 16], [7, 18], [8, 19], [0, 20], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [4, 15], [4, 5], [6, 17], [6, 7], [7, 8], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
