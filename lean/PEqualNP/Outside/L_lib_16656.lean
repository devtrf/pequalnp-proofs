import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16656 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4677668717319441612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
