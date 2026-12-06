import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28871 : (let N : List (List ℕ) := [[1, 5], [2, 6], [3, 9], [4, 11], [0, 1], [1, 8], [2, 7], [2, 3], [1, 2], [3, 10], [3, 4], [0, 4]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
