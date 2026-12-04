import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16507 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16486728261775830784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
