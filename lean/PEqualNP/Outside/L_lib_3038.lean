import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3038 : (∀ m k : ℕ, k ≤ m →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (m*m) C ∧
    C.output < m*m + C.size ∧
    C.size ≤ 2^(32*(k+1)) * (m+1)^2 ∧
    ∀ x : Fin m → Fin m → Bool,
      (C.eval ((List.finRange m).flatMap (fun i => List.ofFn (x i))) = true ↔
        ∃ A : Finset (Fin m), A.card = m-k ∧
          ∀ i ∈ A, ∀ j ∈ A, i < j → x i j = true)) := by
  decide +kernel
