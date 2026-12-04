import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16500 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2251552694674128076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
