import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17242 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14467818496388564053 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
