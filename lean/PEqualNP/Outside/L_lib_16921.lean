import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16921 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13780920304962362743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
