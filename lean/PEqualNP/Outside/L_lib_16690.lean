import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16690 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6341064960825355432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
