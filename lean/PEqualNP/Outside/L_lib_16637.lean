import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16637 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13545342171067986336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
