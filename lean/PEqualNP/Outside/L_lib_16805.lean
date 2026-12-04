import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16805 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6846071914327236832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
