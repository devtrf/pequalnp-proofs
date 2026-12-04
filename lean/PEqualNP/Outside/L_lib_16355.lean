import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16355 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12293103994460160243 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
