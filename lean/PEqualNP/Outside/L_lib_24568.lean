import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24568 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3) (v : Fin n) (b : Fin 3),
  (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧
      (if p.1 = v then b else c p.1) = (if p.2 = v then b else c p.2)).card +
    (Finset.univ.filter fun y : Fin n => adj v y = true ∧ c y = c v).card =
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧ c p.1 = c p.2).card +
    (Finset.univ.filter fun y : Fin n => adj v y = true ∧ c y = b).card) := by
  decide +kernel
