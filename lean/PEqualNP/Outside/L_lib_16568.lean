import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16568 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13522676907048778511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
