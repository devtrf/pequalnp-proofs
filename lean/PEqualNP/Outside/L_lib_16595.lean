import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16595 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56295484711534 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
