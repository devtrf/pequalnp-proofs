import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16807 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9839107943794737139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
