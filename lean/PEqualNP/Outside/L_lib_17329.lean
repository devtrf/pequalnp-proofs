import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17329 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14827478294274061107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
