import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_22380 : (∀ (n : ℕ) (adj : Fin n → Fin n → Prop) (forbid : Fin n → ZMod 3)
  (coeff : Fin n → Fin n → ZMod 3),
  (∀ u v : Fin n, coeff u v ≠ 0 → adj u v ∧ forbid u = forbid v) →
  ¬ (∀ x : Fin n → ZMod 3,
    (Finset.univ : Finset (Fin n)).sum (fun u =>
      (Finset.univ : Finset (Fin n)).sum (fun v =>
        coeff u v * (x u + x v + forbid u))) = 1)) := by
  decide +kernel
