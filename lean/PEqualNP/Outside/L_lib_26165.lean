import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26165 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  decide +kernel
