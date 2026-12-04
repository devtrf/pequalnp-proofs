import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16406 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472330507131615994 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
