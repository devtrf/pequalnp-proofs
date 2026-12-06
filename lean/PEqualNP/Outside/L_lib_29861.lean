import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29861 : (let N : List (List ℕ) := [[1, 10], [2, 4], [3, 9], [1, 11], [2, 5], [3, 6], [2, 7], [3, 8], [2, 3], [0, 3], [3, 12], [1, 2], [1, 13], [1, 3]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
