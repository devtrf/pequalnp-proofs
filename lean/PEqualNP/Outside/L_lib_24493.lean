import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24493 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  ((S.powerset.filter (fun I => (∀ x ∈ I, ∀ y ∈ I, adj x y = false) ∧
      ∀ x ∈ S, x ∉ I → ∃ y ∈ I, adj x y = true)).card) ^ 3 ≤ 3 ^ S.card) := by
  decide +kernel
