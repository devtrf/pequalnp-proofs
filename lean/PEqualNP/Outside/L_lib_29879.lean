import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29879 : (let N : List (List ℕ) := [[1, 2], [2, 3], [4, 5], [4, 9], [5, 6], [6, 10], [7, 12], [8, 14], [0, 2], [2, 4], [6, 11], [6, 7], [7, 13], [7, 8], [8, 15], [0, 8]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
