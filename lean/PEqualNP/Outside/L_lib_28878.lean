import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28878 : (∀ (N : List (List ℕ)) (s : ℕ),
  (∀ w : ℕ, w < N.length → ∀ y : ℕ, y ∈ N.getD w [] → y < N.length) →
  s < N.length →
  (∀ w : ℕ, w < N.length → ∃ x y z : ℕ, x ∈ N.getD w [] ∧ y ∈ N.getD w [] ∧ z ∈ N.getD w [] ∧
     x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) →
  ∃ p q : ℕ → ℕ, p 0 = s ∧
    (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  decide +kernel
