import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2595 : (let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (A : Fin n → Fin n → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents A C → (∀ i, A i i = false) →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let f := forks.card
  ∀ (z h : ℕ), 1 ≤ z →
    (∀ I : Finset (Fin n), (∀ i ∈ I, ∀ k ∈ I, A i k = false) → I.card ≤ z) →
    C.size + 1 ≤ 4*n + h →
      n ≤ z*(20+18*f+6*f.choose 2) + 4*z*(z*(24+12*f+4*f.choose 2)+h)) := by
  decide +kernel
