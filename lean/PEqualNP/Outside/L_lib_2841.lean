import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2841 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ c : ℕ, 0 < c ∧ ∀ v m t h k : ℕ, 2 ≤ m → 0 < t → m < 2^h → k ≤ m →
  c*(4*t*h*m+1) ≤ v →
  let V := Fin v
  let pairs := (Finset.univ : Finset (Finset V)).filter (fun e => e.card = 2)
  ∀ A : Finset (Finset V), A ⊆ pairs → pairs.card ≤ t*A.card →
    ∃ F B : Finset (Finset V), F ⊆ pairs ∧ B ⊆ A ∧ Disjoint F B ∧
      F.card ≤ c*(4*t*h*m+1) ∧ B.card = m.choose 2 ∧
      ∀ (d : ℕ) (tag : Fin d → Option (Finset V)) (base : Fin d → Bool)
        (C : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.FanInTwo C →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack d C → C.output < d+C.size →
        let input := fun (U : Finset (Finset V)) => List.ofFn (fun j : Fin d =>
          (tag j).elim (base j) (fun e => decide (e ∉ F ∪ U)))
        (∀ U ⊆ B, (C.eval (input U) = true ↔
          ∃ col : V → Fin 3, ∀ u w : V, {u,w} ∈ F ∪ U → col u ≠ col w)) →
        let inv := fun (D : PEqualNP.CircuitLowerBounds.Circuit) =>
          (Finset.range D.size).filter (fun j =>
            (PEqualNP.MetaComplexity.NestedCover.gateAt D j).op =
              PEqualNP.CircuitLowerBounds.GateOp.not)
        let moving := (inv C).filter (fun j => ∃ U ⊆ B,
          (C.wires (input U)).getD (d+j) false ≠ (C.wires (input ∅)).getD (d+j) false)
        ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.FanInTwo D ∧
          PEqualNP.MetaComplexity.NestedCover.ReadsBack (m*m) D ∧
          D.output < m*m+D.size ∧ D.size ≤ C.size+2 ∧ (inv D).card ≤ moving.card ∧
          (moving.card = 0 → PEqualNP.MetaComplexity.Monotone2 D) ∧
          ∀ x : Fin m → Fin m → Bool,
            (D.eval ((List.finRange m).flatMap (fun i => List.ofFn (x i))) = true ↔
              ∃ S : Finset (Fin m), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → x i j = true)) := by
  decide +kernel
