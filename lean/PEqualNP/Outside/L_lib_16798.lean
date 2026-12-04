import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16798 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17212617669851414547 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
