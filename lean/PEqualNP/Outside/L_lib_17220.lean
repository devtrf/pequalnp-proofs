import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17220 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131753679670182135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
