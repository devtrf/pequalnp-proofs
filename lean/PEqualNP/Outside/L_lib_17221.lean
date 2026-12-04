import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17221 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (230530355017330816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
