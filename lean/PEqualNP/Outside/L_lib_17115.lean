import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17115 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56223255375904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
