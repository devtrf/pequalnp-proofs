import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16801 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152745508670854596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
