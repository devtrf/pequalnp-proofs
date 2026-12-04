import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16591 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629782091971918456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
