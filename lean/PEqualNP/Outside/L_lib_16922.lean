import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16922 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17564318702092995588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
