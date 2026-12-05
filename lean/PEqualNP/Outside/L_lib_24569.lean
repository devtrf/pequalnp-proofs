import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24569 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (S : Finset (Fin n)),
  (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
  (∀ x y, x ∈ S → adj x y = true → c y = c x + 1 → y ∈ S) →
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧
      (if p.1 ∈ S then c p.1 + 1 else c p.1) = (if p.2 ∈ S then c p.2 + 1 else c p.2)).card +
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧ c p.1 = c p.2 ∧
      ¬(p.1 ∈ S ↔ p.2 ∈ S)).card =
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧ c p.1 = c p.2).card) := by
  decide +kernel
