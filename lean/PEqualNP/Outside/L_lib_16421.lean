import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16421 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17358248345300493223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
