import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16826 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361920525661552874 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
