import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17072 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3473947666131247308 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
