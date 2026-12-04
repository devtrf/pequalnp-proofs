import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16439 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (430662181860330952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
