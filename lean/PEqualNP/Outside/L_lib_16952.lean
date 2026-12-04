import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16952 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207315197429084659 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
