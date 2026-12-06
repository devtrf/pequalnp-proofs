import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_30792 : (let N : List (List ℕ) := [[1, 9], [10, 11], [3, 4], [12, 13], [5, 6], [6, 7], [14, 15], [8, 16], [17, 18, 19], [1, 2], [2, 3, 11], [2, 3], [4, 5, 13], [4, 5], [7, 8, 15], [7, 8], [0, 8], [0, 1, 18, 19], [0, 1, 19], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
