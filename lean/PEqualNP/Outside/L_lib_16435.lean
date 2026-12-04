import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16435 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3920012863774919884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
