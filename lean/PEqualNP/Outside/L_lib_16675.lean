import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16675 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13893830103220469781 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
