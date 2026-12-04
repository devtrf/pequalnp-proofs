import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16375 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2531589239911674048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
