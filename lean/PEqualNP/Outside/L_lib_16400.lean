import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16400 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11739374504600685130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
