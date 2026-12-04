import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17016 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3732920037313739514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
