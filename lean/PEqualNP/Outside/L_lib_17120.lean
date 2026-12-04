import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17120 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674016990659127808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
