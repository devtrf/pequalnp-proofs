import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16765 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835036755431374325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
