import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17061 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659342598968706305 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
