import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16440 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229184382723354798 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
