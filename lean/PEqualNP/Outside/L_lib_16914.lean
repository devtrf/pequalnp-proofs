import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16914 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8584461225113421572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
