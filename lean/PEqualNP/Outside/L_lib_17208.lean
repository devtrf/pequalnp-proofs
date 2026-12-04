import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17208 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13345077464125084991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
