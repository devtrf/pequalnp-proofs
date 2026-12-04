import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16515 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17284794325168758864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
