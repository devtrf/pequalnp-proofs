import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1676 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : Nat, 1 ≤ d → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let s := 3*k/(2*t)
  let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
  let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
  let atWire := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (t+2+C.size))
      (a : Fin k) => (C.wires (raw a)).getD i.val false
  let joined := fun (f g : Fin k → Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size ≤ s ∧
      ∃ i j, atWire C i = f ∧ atWire C j = g
  let names : Finset (Fin k → Bool) := Finset.univ
  let univName := fun (u : Fin k → Bool) => ∀ x, joined u x
  univName (fun _ => false) ∧
  (∀ u, univName u →
    ∃ S : Finset (Fin k → Bool), u ∉ S ∧
      (∀ x ∈ S, joined u x) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ joined x y) ∧
      2^k ≤ S.card^2 * 2^(k/d)) ∧
  ∀ u, ∃ (p : Nat) (B : Fin p → Finset (Fin k → Bool)),
      (∀ i, u ∈ B i ∧ ∀ x ∈ B i, ∀ y ∈ B i, joined x y) ∧
      (∀ x ∈ names, joined u x → ∃ i, x ∈ B i) ∧ p^2 ≤ 2^(k+k/d)) := by
  decide +kernel
