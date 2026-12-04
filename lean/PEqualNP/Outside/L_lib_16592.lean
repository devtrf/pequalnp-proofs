import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16592 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12313047066927496991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
