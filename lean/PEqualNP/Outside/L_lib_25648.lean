import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25648 : (let dec := fun (r budget : ℕ) =>
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, C.size ≤ budget ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧
    ∀ x : Fin (2 ^ r), ∃ w : ℕ, ∀ i : Fin (2 * r),
      (C.wires (List.ofFn (fun h : Fin (2 * r) => decide (h = i)))).getD w false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1))
let layer := fun (n k s : Nat) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Nat),
    C.size ≤ s ∧ 0 < q ∧ q ≤ k ∧ p+q ≤ C.size ∧
    n+n+p ≤ C.output ∧ C.output < n+n+C.size ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+n) C ∧
    (∀ j < C.size,
      let g := PEqualNP.MetaComplexity.NestedCover.gateAt C j
      g.inputs.length = 2 ∧
      (if j < p then g.op = PEqualNP.CircuitLowerBounds.GateOp.or
       else if j < p+q then g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧
         ∀ w ∈ g.inputs, w < n+n+p
       else g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
         ∀ w ∈ g.inputs, n+n+p ≤ w)) ∧
    ∀ i j : Fin n, C.eval (PEqualNP.Represents.oneEach i j) = decide (i ≠ j)
∀ k h u : Nat, 4 ≤ k → 2*h < 2^k →
  dec k u → (∀ v, dec k v → u ≤ v) →
  let n := 2^k-h
  let base := 2*(2^k)-1+u
  ∃ p : Nat, (∀ s, layer n k s ↔ p ≤ s) ∧
    p+3*h+h/(2^(k/2)-1) ≤ base ∧
    (h+1 < 2^(k-2) → base ≤ p+3*h+h*(u-2^k)/(2^k))) := by
  decide +kernel
