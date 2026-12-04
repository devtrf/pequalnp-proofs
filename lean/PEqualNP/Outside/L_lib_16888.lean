import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16888 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364604649199649984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
