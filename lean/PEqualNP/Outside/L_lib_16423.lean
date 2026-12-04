import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16423 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770962279892254635 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
