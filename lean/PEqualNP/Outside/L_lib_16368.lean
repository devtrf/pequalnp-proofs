import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16368 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144130276621598958 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
