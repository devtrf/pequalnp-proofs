import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16586 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151147767856024782 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
