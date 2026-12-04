import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17241 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17050909254579445599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
