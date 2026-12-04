import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16787 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689246134672337568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
