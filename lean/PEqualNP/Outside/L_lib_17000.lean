import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17000 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17050890606576005027 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
