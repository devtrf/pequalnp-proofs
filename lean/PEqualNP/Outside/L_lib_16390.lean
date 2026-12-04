import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16390 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12273739542271361024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  decide +kernel
