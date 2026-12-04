import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17156 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2451402977613739890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
