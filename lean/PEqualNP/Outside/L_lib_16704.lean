import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16704 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446092942418161612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
