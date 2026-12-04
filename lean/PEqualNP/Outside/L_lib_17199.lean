import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17199 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45231300460211368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
