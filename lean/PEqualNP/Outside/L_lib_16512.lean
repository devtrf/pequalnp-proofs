import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16512 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361381807515632836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
