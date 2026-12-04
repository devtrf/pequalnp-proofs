import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17067 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398876103977517077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
