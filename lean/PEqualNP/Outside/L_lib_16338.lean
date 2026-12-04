import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16338 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362816648899053 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
