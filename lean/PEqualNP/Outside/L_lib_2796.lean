import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2796 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 1 ≤ n →
  let E := (Fin n × Fin (n+1)) ⊕ (Fin (n+1) × Fin n)
  let sign := fun (A : Finset E) (e : E) => if e ∈ A then (1 : Int) else -1
  let gradient := fun (A : Finset E) =>
    ∃ h : Nat → Nat → Int,
      (∀ i : Fin n, ∀ j : Fin (n+1), h (i.val+1) j.val - h i.val j.val = sign A (.inl (i,j))) ∧
      (∀ i : Fin (n+1), ∀ j : Fin n, h i.val (j.val+1) - h i.val j.val = sign A (.inr (i,j)))
  let hierarchy := fun (B : Nat) =>
      (∃ cuts : Finset (Finset E), Finset.univ ∈ cuts ∧
        (∀ S ∈ cuts, S.Nonempty) ∧
        (∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
        (∀ S ∈ cuts, 2 ≤ S.card → ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S) ∧
        ∃ (encode : Finset E → Finset E → Fin B)
          (readout : Finset E → Fin B → Finset E → Prop),
          ∀ S ∈ cuts, ∀ X Y : Finset E, X ⊆ S → Disjoint S Y →
            (gradient (X ∪ Y) ↔ readout S (encode S X) Y))
  (∀ A, gradient A ↔ ∀ i j : Fin n,
    sign A (.inl (i,j.castSucc)) + sign A (.inr (i.succ,j)) =
    sign A (.inr (i.castSucc,j)) + sign A (.inl (i,j.succ))) ∧
  hierarchy (2^(8*n+1)) ∧ ∀ B, hierarchy B → 2^((n+26)/27) ≤ B) := by
  decide +kernel
