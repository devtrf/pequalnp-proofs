import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17328 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321848506010694112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
