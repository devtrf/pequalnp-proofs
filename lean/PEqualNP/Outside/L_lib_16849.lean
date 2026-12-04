import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16849 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749547366743124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
