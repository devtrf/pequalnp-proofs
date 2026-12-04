import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16743 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072285203722858750 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
