import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16984 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15445935981208796661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
