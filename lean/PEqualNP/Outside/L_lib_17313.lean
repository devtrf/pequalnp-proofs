import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17313 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336628507488143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
