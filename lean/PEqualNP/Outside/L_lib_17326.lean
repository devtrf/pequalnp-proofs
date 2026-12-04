import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17326 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829722184988590577 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
