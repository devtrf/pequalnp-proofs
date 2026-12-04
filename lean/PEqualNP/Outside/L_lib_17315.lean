import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17315 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443028569084561548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
