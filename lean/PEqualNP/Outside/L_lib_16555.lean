import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16555 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13907046108731725252 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
