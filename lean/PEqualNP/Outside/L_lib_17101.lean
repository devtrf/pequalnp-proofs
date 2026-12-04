import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17101 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249983465410268990 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
