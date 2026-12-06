import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2347 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : ℕ, 2 ≤ d →
  let N := 2^d
  let W := (3*d+3)*2^((d+1)/2)
  let dot := fun (i j : Fin N) => decide (
    ((List.range d).countP (fun t => i.val.testBit t && j.val.testBit t)) % 2 = 1)
  let good := fun (B : (Fin N → Bool) × (Fin N → Bool)) =>
    ∀ g k : ℕ, 0 < k → g+k+2 = 2*N →
      let fits := ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ)
          (L : (Fin k → Bool) → Bool),
        C.size ≤ g ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+N) C ∧
        (∀ i, tap i < N+N+C.size) ∧
        ∀ i j, L (fun z => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap z) false) =
          xor (dot i j) (xor (B.1 i) (B.2 j))
      (g+W+1 ≤ N/4 → fits) ∧ (fits → g ≤ N/4+W)
  2^(d*d) * (Finset.univ.filter (fun B : (Fin N → Bool) × (Fin N → Bool) => ¬ good B)).card
    ≤ 2^(2*N)) := by
  decide +kernel
