import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17236 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15923706839803125504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
