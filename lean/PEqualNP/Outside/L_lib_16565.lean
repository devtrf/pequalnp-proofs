import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16565 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085035481531093811 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
