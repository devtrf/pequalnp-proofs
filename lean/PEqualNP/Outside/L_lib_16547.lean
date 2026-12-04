import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16547 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16076441349204405930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
