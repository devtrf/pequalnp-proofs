import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_30162 : (let N : List (List ℕ) := [[1, 3], [2, 4], [4, 5], [1, 8], [5, 10], [6, 7], [7, 12], [0, 13], [2, 9], [1, 2], [5, 11], [5, 6], [7, 14], [0, 15], [0, 7], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
