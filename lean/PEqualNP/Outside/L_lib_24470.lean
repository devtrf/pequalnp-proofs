import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24470 : (∀ (n k : ℕ), 0 < k → ∀ (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ a, ∃ b : Fin n → Bool, ∀ u v, adj a u = true → adj a v = true → adj u v = true → b u ≠ b v) →
  ∃ c : Fin n → Fin (2 * (n / k) + k), ∀ u v, adj u v = true → c u ≠ c v) := by
  decide +kernel
