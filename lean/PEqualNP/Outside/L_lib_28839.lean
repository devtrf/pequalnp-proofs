import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28839 : (let N : List (List ℕ) := [[1, 5], [7, 9], [0, 6], [0, 4], [0, 1], [1, 8], [0, 3], [2, 10], [1, 7], [2, 7], [2, 6]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
