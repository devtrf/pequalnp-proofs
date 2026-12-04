import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16711 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8594401085110942408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
