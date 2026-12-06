import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2753 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m q w : Nat, 0 < w → w ≤ q →
  ∀ A : Fin q → Finset (Fin n), ∀ B : Fin q → Finset (Fin m),
  (∀ j, (A j).Nonempty ∧ (B j).Nonempty) →
  let N := n+m
  let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    C.gates.flatMap (fun g => g.inputs) ++ [C.output]
  let forks := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (N+j))
  let legal := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.TopForm.IsAO2 N C ∧ C.output < N+C.size ∧
      ∀ j : Fin C.size, 0 < (pins C).count (N+j.val)
  let layered := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    let gate := PEqualNP.MetaComplexity.NestedCover.gateAt C
    let edge := fun a b : Nat => ∃ j < C.size, b = N+j ∧ a ∈ (gate j).inputs
    ∃ tag : Nat → Nat, (∀ i < n, tag i = 0) ∧ (∀ i, n ≤ i → i < N → tag i = 1) ∧
      tag C.output = 2 ∧
      (∀ j < C.size, ((gate j).op = .or → ∀ v ∈ (gate j).inputs, tag v = tag (N+j)) ∧
        ((gate j).op = .and → (gate j).inputs.map tag = [0,1] ∧ tag (N+j) = 2)) ∧
      (∀ j ∈ forks C, tag (N+j) ≤ 1) ∧
      ∀ i ∈ forks C, ∀ j ∈ forks C, i ≠ j → ¬ Relation.TransGen edge (N+i) (N+j)
  let blocks := (q+w-1)/w
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ layered C ∧
    (C.gates.filter (fun g => decide (g.op = .and))).length = q ∧
    C.size+1 ≤ N*blocks + 2*q*(2^w+2) ∧
    (forks C).card ≤ (if w = 1 then 0 else 2*blocks*2^w) ∧
    ∀ (x : Fin n → Bool) (y : Fin m → Bool),
      C.eval (List.ofFn x ++ List.ofFn y) =
        decide (∃ j : Fin q, (∃ i ∈ A j, x i = true) ∧ (∃ i ∈ B j, y i = true))) := by
  decide +kernel
