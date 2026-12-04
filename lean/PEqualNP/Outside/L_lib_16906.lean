import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16906 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13816972427936972342 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
