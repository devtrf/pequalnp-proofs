import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2815 : (∀ (d q : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (side : ℕ → Bool)
    (data : (Fin q → Bool) → Fin d → Bool) (fixed : Fin d → Bool)
    (P Q : Finset (Fin d)) (row col : Fin q → Fin d),
  PEqualNP.MetaComplexity.NestedCover.ReadsBack d C → C.output < d+C.size →
  Disjoint P Q → (∀ j ∈ P ∪ Q, side j.val = false) →
  (∀ i, row i ∈ P ∧ col i ∈ Q) →
  (∀ (x : Fin q → Bool) (i : Fin q),
    C.eval (List.ofFn (fun j : Fin d => if side j.val then data x j else
      if j ∈ P ∪ Q then decide (j ≠ row i ∧ j ≠ col i) else fixed j)) = x i) →
  let reads := fun (w j : ℕ) =>
    (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.contains w
  let forward := (Finset.range (d+C.size)).filter (fun w => side w &&
    ((w == C.output) || (List.range C.size).any (fun j => !(side (d+j)) && reads w j)))
  let replies := fun w : ℕ => (Finset.range w).filter (fun r => !(side r) &&
    (List.range C.size).any (fun j => decide (d+j ≤ w) && side (d+j) && reads r j))
  let patterns := fun (T : Finset (Fin d)) (w : ℕ) =>
    min T.card (1+(T.filter (fun j => j.val ∈ replies w)).card)
  q ≤ ∑ w ∈ forward, patterns P w * patterns Q w *
    2^((replies w).filter (fun r => d ≤ r)).card) := by
  decide +kernel
