import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16608 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (376911666965843744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
