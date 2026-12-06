import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28976 : (let N : List (List ℕ) := [[5, 6], [2, 3], [7, 8], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
