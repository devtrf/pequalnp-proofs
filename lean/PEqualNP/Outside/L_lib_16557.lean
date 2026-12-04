import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16557 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11598955436538545220 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
