import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16331 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2450070640322701896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
