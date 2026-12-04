import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17060 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361645965336916275 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
