import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16982 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12252811755763931216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
