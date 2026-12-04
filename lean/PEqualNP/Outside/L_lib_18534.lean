import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18534 : ((∀ b t : ℕ, 2 ≤ b → 1 ≤ t → 2 ^ t * b ^ t ≤ b ^ (2 * t)) ∧
(∀ b t : ℕ, 3 ≤ b → 1 ≤ t → 2 ^ t * b ^ t < b ^ (2 * t)) ∧
(3 * 5 ^ 4 < 16 * 168 ∧ 3 * 6 ^ 4 < 16 * 364 ∧
  16 * 168 < 3 * 6 ^ 4 ∧ 16 * 168 < 3 * 7 ^ 4 ∧ 16 * 364 < 3 * 7 ^ 4) ∧
(∀ k : ℕ, k * (k + 1) = k * k + k ∧ (2 ≤ k → 2 * k < k * (k + 1)) ∧ (4 ≤ k → 4 * k < k * (k + 1))) ∧
(∀ mu delta : ℤ,
  (mu + delta) * (mu + delta) - (mu - delta) * (mu - delta) = 4 * mu * delta ∧
  (0 < delta → (delta * delta < mu * delta ↔ delta < mu)))) := by
  decide +kernel
