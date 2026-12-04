import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17301 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4740110936160355584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
