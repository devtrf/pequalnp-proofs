import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16436 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014674142363699386 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
