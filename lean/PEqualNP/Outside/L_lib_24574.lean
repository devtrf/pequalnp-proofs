import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24574 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (S : Finset (Fin n)),
  (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
  ((∀ x y, adj x y = true →
      (if x ∈ S then c x + 1 else c x) = (if y ∈ S then c y + 1 else c y) → c x = c y) ↔
   (∀ x y, x ∈ S → y ∉ S → adj x y = true → c y ≠ c x + 1))) := by
  decide +kernel
