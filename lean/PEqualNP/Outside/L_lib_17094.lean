import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17094 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11586636820239024778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
