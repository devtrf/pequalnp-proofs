import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26222 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 8), (1, 3), (1, 6), (1, 7), (2, 4), (2, 5), (2, 7), (3, 6), (4, 5), (4, 6), (4, 7), (5, 8), (6, 7), (6, 8)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  decide +kernel
