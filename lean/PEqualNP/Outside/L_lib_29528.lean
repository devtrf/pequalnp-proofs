import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_29528 : (let N : List (List ℕ) := [[1, 12], [2, 12], [3, 14], [4, 5], [5, 16], [6, 7], [7, 18], [8, 9], [9, 20], [10, 11], [11, 22], [0, 13], [13, 14], [1, 14], [15, 16], [3, 16], [17, 18], [5, 18], [19, 20], [7, 20], [21, 22], [9, 22], [0, 23], [11, 12]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
