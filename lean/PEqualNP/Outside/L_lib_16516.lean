import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16516 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18306193540922714154 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
