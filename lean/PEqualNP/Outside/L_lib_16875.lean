import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16875 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11598915977307205280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
