import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29162 : (let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 5], [5, 12], [0, 6], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
