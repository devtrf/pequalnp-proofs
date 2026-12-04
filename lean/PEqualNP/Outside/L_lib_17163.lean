import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17163 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196767644648752708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
