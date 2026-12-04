import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16669 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18159644016130129968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
