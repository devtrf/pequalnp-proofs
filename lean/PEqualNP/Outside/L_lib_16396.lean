import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16396 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082210816025742031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
