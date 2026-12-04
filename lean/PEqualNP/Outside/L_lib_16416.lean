import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16416 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1528884868828672000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
