import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16601 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16340090858236018527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
