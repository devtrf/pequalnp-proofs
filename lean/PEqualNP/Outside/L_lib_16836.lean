import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16836 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17325348251559264802 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
