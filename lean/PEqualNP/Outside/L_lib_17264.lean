import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17264 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2008570108163317514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
