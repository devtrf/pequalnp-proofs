import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17256 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433985028456488963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
