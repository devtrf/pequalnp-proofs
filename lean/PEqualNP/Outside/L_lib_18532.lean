import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18532 : ((∀ (alpha cx cy cz : ZMod 3), alpha ≠ 0 → alpha * cx + alpha * cy + alpha * cz = 0 →
  (cx = cy ∧ cy = cz) ∨ (cx ≠ cy ∧ cx ≠ cz ∧ cy ≠ cz)) ∧
(∀ (alpha cx cy : ZMod 3), alpha ≠ 0 → alpha * cx - alpha * cy = 0 → cx = cy) ∧
(∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ u v : Fin n, adj u v = true → c u ≠ c v) →
  ∀ (alpha : ZMod 3) (x y z w : Fin n),
    alpha ≠ 0 → alpha * c x + alpha * c y + alpha * c z = 0 → adj x y = true →
    (c x ≠ c z ∧ c y ≠ c z) ∧
    (adj w x = true → adj w z = true → c w = c y))) := by
  decide +kernel
