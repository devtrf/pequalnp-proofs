import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16961 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3362551379464880122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
