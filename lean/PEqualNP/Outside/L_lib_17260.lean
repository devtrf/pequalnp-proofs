import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17260 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3680196647456014330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
