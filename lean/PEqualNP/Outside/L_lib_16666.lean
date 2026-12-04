import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16666 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17097147724208263119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
