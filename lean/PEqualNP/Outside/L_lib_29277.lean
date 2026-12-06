import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29277 : (let N : List (List ℕ) := [[1, 9], [2, 11], [3, 4], [4, 12], [5, 6], [6, 14], [7, 15], [8, 16], [0, 1], [1, 10], [1, 2], [2, 3], [4, 13], [4, 5], [6, 7], [7, 8], [0, 8]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
