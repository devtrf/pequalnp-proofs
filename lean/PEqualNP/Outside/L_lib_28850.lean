import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28850 : (let N : List (List ℕ) := [[6, 8], [0, 4], [1, 3], [1, 11], [0, 5], [0, 8], [7, 8], [2, 8], [2, 9], [2, 10], [2, 3], [0, 1]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
