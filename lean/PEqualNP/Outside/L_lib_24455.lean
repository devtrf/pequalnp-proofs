import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24455 : (∀ (n : ℕ) (Adj : Fin n → Fin n → Prop)
    (c : Fin n → ZMod 3), (∀ x y, Adj x y → c x ≠ c y) →
    ∀ (a : Fin n → ZMod 3 → ℤ) (b : ℤ),
    (∀ c' : Fin n → ZMod 3, (∀ x y, Adj x y → c' x ≠ c' y) → ∑ v, a v (c' v) ≤ b) →
    ∑ v, ∑ k, a v k ≤ 3 * b) := by
  decide +kernel
