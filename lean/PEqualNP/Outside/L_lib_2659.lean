import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2659 : (∀ p : ℕ, 2 ≤ p →
  let n := 2*p
  let A := fun (i j : Fin n) => decide (i.val / 2 = j.val / 2 ∧
    (i.val % 2 = 0 ∨ j.val % 2 = 0))
  (∀ h s : ℕ,
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.TopForm.IsAO2 (n+n) C ∧ C.output < n+n+C.size ∧
      PEqualNP.Represents.Represents A C ∧ C.size ≤ s ∧
      let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
      ((Finset.range C.size).filter (fun j => 2 ≤ pins.count (n+n+j))).card ≤ h) ↔
    5*p ≤ s + 1 + min h (p/2)) ∧
  ∀ s : ℕ, PEqualNP.Represents.RepSizeAtMost A s ↔ 5*p ≤ s + 1 + p/2) := by
  decide +kernel
