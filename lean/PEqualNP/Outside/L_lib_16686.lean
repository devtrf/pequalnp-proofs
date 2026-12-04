import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16686 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17358210828763709647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
