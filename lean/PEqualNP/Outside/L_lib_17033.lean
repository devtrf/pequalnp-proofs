import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17033 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9852712671336420853 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
