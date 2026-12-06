import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2506 : (let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let q := fun (i : Fin n) => (pins C).count i.val + (pins C).count (n+i.val)
  let f := forks.card
  (∀ t : ℕ, 2 ≤ t →
    let U := (∑ j ∈ Finset.range t, f.choose j * 2^(t-j)) +
      (∑ a ∈ Finset.Icc 1 (t/2), f.choose a)
    (Finset.univ.filter (fun i : Fin n => q i ≤ t)).card ≤ U ∧
      (t+1)*n + f ≤ C.size + 1 + (t-1)*U) ∧
  (C.size < 4*n → n+f ≤ 48 + 27*f + 15*f.choose 2 + 6*f.choose 3)) := by
  decide +kernel
