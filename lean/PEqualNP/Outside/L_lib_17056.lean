import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17056 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14902060151637742431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
