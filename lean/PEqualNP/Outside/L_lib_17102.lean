import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17102 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18089741079661231103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
