import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16596 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14965373252937414519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
