import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16964 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350664353063930077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
