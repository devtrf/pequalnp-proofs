import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16771 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442268580634433936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
