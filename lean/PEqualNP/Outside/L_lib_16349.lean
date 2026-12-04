import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16349 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5751059338322955502 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
