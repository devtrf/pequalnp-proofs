import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26314 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3), (2, 5), (2, 7), (2, 9), (3, 4), (3, 6), (4, 8), (5, 6), (5, 7), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  decide +kernel
