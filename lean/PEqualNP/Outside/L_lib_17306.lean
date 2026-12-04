import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17306 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18360113555704462097 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
