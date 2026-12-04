import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17205 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6944691914268442794 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
