import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16928 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15625484703592677292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
