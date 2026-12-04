import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16425 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (287671454944654242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
