import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29121 : (let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 12], [13, 14], [0, 6], [0, 1], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [5, 14, 15], [5, 6, 15], [5, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
