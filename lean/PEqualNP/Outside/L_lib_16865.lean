import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16865 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9182989724538682288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
