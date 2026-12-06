import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26361 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 6), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  decide +kernel
