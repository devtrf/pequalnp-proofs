import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16793 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339421664051483989 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
