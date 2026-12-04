import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16791 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17874216127581649919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
