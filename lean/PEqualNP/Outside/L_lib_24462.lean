import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24462 : (∀ (n q : ℕ), 0 < q → ∀ (adj : Fin n → Fin n → Bool),
    (∀ v, n ≤ q * (Finset.univ.filter fun u => u = v ∨ adj u v = true).card) →
    ∃ D : Finset (Fin n), (∀ v, v ∉ D → ∃ u ∈ D, adj u v = true) ∧
      D.card ≤ q * (Nat.log 2 n + 1)) := by
  decide +kernel
