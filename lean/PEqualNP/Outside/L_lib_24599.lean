import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24599 : (∀ (n r r' m k : ℕ) (o : Bool) (rules : List PEqualNP.UniformTemplate.Rule),
  1 ≤ n → r ≤ r' → PEqualNP.UniformTemplate.WellFormed r o rules = true →
  PEqualNP.UniformTemplate.WellFormed r' o rules = true ∧ PEqualNP.UniformTemplate.WellFormed r' true rules = true ∧
  PEqualNP.UniformTemplate.iter n r' m rules k (rules.map fun _ => 0) =
    (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)).map
      (fun w => PEqualNP.UniformTemplate.maskOf (n ^ r') (fun t => Nat.testBit w (t % n ^ r)))) := by
  decide +kernel
