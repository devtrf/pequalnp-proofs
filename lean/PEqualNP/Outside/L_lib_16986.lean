import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16986 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17577830549818834693 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
