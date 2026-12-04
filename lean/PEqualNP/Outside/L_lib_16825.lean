import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16825 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14612756857812415487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
