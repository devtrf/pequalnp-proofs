import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17286 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197219494375259907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
