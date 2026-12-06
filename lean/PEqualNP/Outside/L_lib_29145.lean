import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29145 : (let N : List (List ℕ) := [[2, 7], [6, 12], [3, 4], [4, 9], [5, 10], [1, 11], [0, 13], [2, 8], [2, 3], [4, 5], [1, 5], [1, 6], [0, 6], [0, 2]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
