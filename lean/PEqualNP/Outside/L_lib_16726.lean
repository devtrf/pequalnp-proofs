import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16726 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18384537155443499040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
