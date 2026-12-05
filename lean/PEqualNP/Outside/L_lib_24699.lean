import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24699 : (∀ (n r m i : ℕ) (A B : List PEqualNP.UniformTemplate.Rule),
  let T : List PEqualNP.UniformTemplate.Rule := A ++ (PEqualNP.UniformTemplate.Rule.prev i :: B);
  (∀ prv : List ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m T prv) (A.length + 1) = PEqualNP.UniformTemplate.getRel prv i) ∧
  PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T 1 (T.map fun _ => 0)) (A.length + 1) = 0 ∧
  ∀ k : ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T (k + 1) (T.map fun _ => 0)) (A.length + 1) =
    PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0)) i) := by
  decide +kernel
