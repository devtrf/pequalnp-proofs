import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16685 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18232032551089077759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
