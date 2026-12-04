import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16683 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14846356247120771784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
