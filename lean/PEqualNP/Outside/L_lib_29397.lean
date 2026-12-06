import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29397 : (let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 5], [5, 17], [18, 19], [7, 8], [20, 21], [9, 22], [10, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [5, 6], [6, 7, 19], [6, 7], [8, 9, 21], [8, 9], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 23 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
