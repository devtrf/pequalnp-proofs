import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17232 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17351263087788822864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
