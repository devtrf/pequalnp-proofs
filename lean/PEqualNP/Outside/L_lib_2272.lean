import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2272 : (∀ (k : Nat) (a : Fin k → Nat) (w r : Nat), 0 < k → (∀ i, 0 < a i) → 0 < w →
  let P := (i : Fin k) × Fin (a i)
  let D := (i : Fin k) → Fin (a i)
  let M := (i : Fin k) → Finset (Fin (a i))
  let N := Fintype.card P
  let d := Finset.univ.sum (fun i => (a i - 1) / w)
  ∀ idx : Fin N ≃ P,
    let works := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+2) C ∧
      C.output < N+2+C.size ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
      ∃ tap : P → Fin (N+2+C.size), ∀ x : M,
        let wires := List.ofFn (fun j : Fin N => decide ((idx j).2 ∈ x (idx j).1)) ++ [false,true]
        let live := Finset.univ.filter (fun t : D => ∀ i, t i ∈ x i)
        (C.eval wires = true ↔ live.Nonempty) ∧
        ∃ W : Finset D, W ⊆ live ∧ W.card ≤ w ∧ (W.Nonempty ↔ live.Nonempty) ∧
          ∀ p : P, ((C.wires wires).getD (tap p).val false = true ↔ ∃ t ∈ W, t p.1 = p.2)
    ((∃ C, works C) ↔ d < 2^r) ∧
      (d < 2^r → ∃ C, works C ∧ C.size ≤ 32*(N+1)^2)) := by
  decide +kernel
