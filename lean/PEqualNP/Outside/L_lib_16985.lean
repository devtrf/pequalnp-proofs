import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16985 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321770505222729904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
