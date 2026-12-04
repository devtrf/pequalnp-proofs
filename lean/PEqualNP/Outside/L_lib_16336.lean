import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16336 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150247002976992176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
