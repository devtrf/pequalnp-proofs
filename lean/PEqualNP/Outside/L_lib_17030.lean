import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17030 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6799883484041842704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
