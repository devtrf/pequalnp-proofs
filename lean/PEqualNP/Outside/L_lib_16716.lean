import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16716 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250003140355932403 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
