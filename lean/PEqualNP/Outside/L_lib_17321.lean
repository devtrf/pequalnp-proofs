import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17321 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446641832301629199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
