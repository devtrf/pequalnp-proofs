import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17245 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766402351387180800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
