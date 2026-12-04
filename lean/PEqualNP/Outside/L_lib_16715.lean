import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16715 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17564588043418271759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
