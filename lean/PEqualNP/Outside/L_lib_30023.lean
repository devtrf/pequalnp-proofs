import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_30023 : (let N : List (List ℕ) := [[1, 7], [2, 4], [3, 11], [5, 6], [2, 10], [6, 13], [0, 15], [1, 8], [4, 9], [1, 4], [2, 3], [3, 12], [3, 5], [6, 14], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
