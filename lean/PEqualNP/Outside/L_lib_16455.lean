import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16455 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23926395311034318 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
