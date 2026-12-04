import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17198 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11791448464664295398 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
