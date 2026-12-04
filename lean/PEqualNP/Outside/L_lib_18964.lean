import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18964 : (∀ (c : Fin 5 → Fin 3),
  ∃ (ι : Fin 4 ↪ Fin 5),
    (∃ a : Fin 3, 3 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun i => c (ι i) = a)).card) ∨
    (∀ a : Fin 3, ∃ i : Fin 4, c (ι i) = a)) := by
  decide +kernel
