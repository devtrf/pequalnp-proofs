import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16996 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250072277799223103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
