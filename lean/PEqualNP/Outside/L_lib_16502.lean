import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16502 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441940233584889281 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
