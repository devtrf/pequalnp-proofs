import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17007 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17579523003121930500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
