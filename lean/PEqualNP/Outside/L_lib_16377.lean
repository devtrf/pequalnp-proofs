import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16377 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67835400997218978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
