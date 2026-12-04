import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18553 : ((∀ a b s : ZMod 3, a ≠ b → ((a + b + s = 0) ↔ (a ≠ s ∧ b ≠ s))) ∧
(∀ a b : ZMod 3, a ≠ b → ∃ s : ZMod 3, (a ≠ s ∧ b ≠ s) ∧ ∀ t : ZMod 3, (a ≠ t ∧ b ≠ t) → t = s) ∧
(∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (volt : Fin n → Fin n → ZMod 3) (c : Fin n → ZMod 3) (k : ZMod 3),
  (∀ u v : Fin n, adj u v = true → c v - c u + volt u v ≠ 0) ↔
  (∀ u v : Fin n, adj u v = true → (c v + k) - (c u + k) + volt u v ≠ 0)) ∧
(∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (s k : ZMod 3), s ≠ 0 →
  ((∀ u v : Fin n, adj u v = true → c v ≠ c u) ↔
   (∀ u v : Fin n, adj u v = true → s * c v + k ≠ s * c u + k))) ∧
(((1 : ZMod 3) - (0 : ZMod 3) + (1 : ZMod 3) ≠ 0) ∧ (2 * (1 : ZMod 3) - 2 * (0 : ZMod 3) + (1 : ZMod 3) = 0))) := by
  decide +kernel
