import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16627 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392700032325017436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
