import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17314 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18104194550280815877 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
