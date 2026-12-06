import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2520 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k : Nat, ∀ f : Finset (Fin n) → Int,
  let val := fun (a : Fin n → Int) (S : Finset (Fin n)) => f S + ∑ i ∈ S, a i
  let opt := fun (a : Fin n → Int) (S : Finset (Fin n)) =>
    S.card = k ∧ ∀ T : Finset (Fin n), T.card = k → val a S ≤ val a T
  let four := ∀ (P : Finset (Fin n)) (i j l m : Fin n), P.card+2 = k →
    i ∉ P → j ∉ P → l ∉ P → m ∉ P → i ≠ j → i ≠ l → i ≠ m →
    j ≠ l → j ≠ m → l ≠ m →
    min (f (insert i (insert l P)) + f (insert j (insert m P)))
        (f (insert i (insert m P)) + f (insert j (insert l P))) ≤
      f (insert i (insert j P)) + f (insert l (insert m P))
  let separate := ∀ (a : Fin n → Int) (I U : Finset (Fin n)), I ⊆ U →
    (∃ X : Finset (Fin n), opt a X ∧ I ⊆ X) →
    (∃ Y : Finset (Fin n), opt a Y ∧ Y ⊆ U) →
    ∃ Z : Finset (Fin n), opt a Z ∧ I ⊆ Z ∧ Z ⊆ U
  let single := ∀ (a : Fin n → Int) (i j : Fin n), i ≠ j →
    (∃ X : Finset (Fin n), opt a X ∧ i ∈ X) →
    (∃ Y : Finset (Fin n), opt a Y ∧ j ∉ Y) →
    ∃ Z : Finset (Fin n), opt a Z ∧ i ∈ Z ∧ j ∉ Z
  (four ↔ separate) ∧ (four ↔ single)) := by
  decide +kernel
