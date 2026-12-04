import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16895 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428916595933842160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
