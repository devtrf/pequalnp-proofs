import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16393 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302063692569951476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
