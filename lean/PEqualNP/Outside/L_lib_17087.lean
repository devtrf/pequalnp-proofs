import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17087 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229569055823249656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
