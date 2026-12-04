import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16401 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18425351646110506847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
