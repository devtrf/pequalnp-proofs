import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17136 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4337190744969170090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
