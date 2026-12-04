import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17085 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10633864119673815586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
