import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17035 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302145678006585584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
