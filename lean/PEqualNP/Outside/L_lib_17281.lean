import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17281 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8602569505315127488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
