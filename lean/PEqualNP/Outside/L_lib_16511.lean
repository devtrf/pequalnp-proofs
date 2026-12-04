import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16511 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149970164020797697 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
