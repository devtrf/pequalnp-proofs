import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16845 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217240404257623119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
