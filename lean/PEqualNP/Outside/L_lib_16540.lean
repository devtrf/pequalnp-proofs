import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16540 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18139338584065032447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
