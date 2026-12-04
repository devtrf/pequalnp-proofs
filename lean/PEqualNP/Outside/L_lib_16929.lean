import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16929 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348090889637993744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
