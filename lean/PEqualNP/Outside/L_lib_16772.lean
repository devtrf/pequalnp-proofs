import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16772 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914820069123096578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  decide +kernel
