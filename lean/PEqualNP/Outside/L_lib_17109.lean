import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17109 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17308072385913750819 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
