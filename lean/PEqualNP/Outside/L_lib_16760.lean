import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16760 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446482115586367439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
