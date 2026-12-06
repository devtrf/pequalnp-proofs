import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29139 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
