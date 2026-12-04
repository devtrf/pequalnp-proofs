import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17071 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18307693309476143104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
