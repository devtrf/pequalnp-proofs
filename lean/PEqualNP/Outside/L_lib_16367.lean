import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16367 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (938437568310201344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
