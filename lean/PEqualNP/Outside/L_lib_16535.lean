import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16535 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922121405917035178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
