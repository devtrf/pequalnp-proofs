import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17142 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6649807605403222016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
