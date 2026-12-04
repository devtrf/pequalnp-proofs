import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16356 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6179032973313261762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
