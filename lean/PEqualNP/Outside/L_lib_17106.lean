import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17106 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948974827238117120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
