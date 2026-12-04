import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16882 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996781205777350400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
