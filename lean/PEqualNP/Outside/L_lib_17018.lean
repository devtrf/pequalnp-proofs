import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17018 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14612174773909228425 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
