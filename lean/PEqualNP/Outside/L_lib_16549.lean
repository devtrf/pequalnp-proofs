import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16549 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18377202508734419024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
