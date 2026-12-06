import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26154 : (∀ (N : List (List ℕ)) (u v x : ℕ) (B : ℕ → Prop),
  (∀ q : ℕ → ℕ, q 0 = v → (∀ i : ℕ, q (i + 1) ∈ N.getD (q i) []) → (∀ i : ℕ, q i ≠ u) →
     ∀ b : ℕ, B b → ∃ i : ℕ, q i = b) →
  (∀ p : ℕ → ℕ, p 0 = u → (∀ i : ℕ, p (i + 1) ∈ N.getD (p i) []) → (∀ i : ℕ, ¬ B (p i)) →
     ∃ i : ℕ, p i = x) →
  ∀ p q : ℕ → ℕ, p 0 = u → q 0 = v →
    (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) → (∀ i j : ℕ, p i ≠ q j) →
    ∃ i : ℕ, p i = x) := by
  decide +kernel
