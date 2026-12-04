import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16780 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12722968090461286451 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
