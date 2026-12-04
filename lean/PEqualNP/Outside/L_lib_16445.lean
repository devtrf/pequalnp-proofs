import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16445 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17357430326086928939 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
