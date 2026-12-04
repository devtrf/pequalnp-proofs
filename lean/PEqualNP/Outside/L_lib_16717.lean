import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16717 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915707120616931331 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
