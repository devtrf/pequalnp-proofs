import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16725 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446468122047066026 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
