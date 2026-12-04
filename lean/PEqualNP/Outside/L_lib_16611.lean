import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16611 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14723899955657165823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
