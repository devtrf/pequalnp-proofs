import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17223 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361474568923429940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
