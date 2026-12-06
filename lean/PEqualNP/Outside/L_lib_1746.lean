import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1746 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let V := Fin p
let Mask := Finset V
∀ r : V → V → Prop, (∀ i, ¬ r i i) →
(∀ i j k, r i j → r j k → r i k) →
let ideal := fun (X : Mask) => ∀ i j : V, r i j → j ∈ X → i ∈ X
let J := Finset.univ.filter ideal
let slots := fun (A : Mask) => 2^((A.filter (fun i => ∀ j ∈ A, ¬ r i j)).card)
let W := J.sum slots
let base := fun (X : Mask) => (J.filter (fun A => A ⊆ X)).sum (fun A => slots A / 2)
let bit := fun (f : Mask → Bool) (X : Mask) => if f X then 1 else 0
(∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : V → Fin n)
    (w : Fin n → Nat) (S D : Finset (Fin n)),
  n = 2*(p+W) ∧ W ≤ 3^p ∧ D.card = W ∧ Function.Injective s ∧
  (∀ i, w (s i) = a i ∧ s i ∈ S) ∧ (∀ t ∈ D, w t = 1 ∧ t ∉ S) ∧
  (∀ t, 0 < w t) ∧ (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ S ↔ e.2 ∉ S)) ∧
  ∀ f : Mask → Bool, ∃ R : Finset (Fin n), R ⊆ D ∧
    let cost := fun (C : Finset (Fin n)) => C.sum (fun i => w i + if i ∈ R then 1 else 0)
    let floorCost := Finset.univ.sum a + W
    let hit := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    (∀ C, hit C → floorCost ≤ cost C) ∧
    ∀ X : Mask, (Finset.univ.filter (fun C : Finset (Fin n) =>
      hit C ∧ cost C = floorCost ∧ Finset.univ.filter (fun i => s i ∉ C) = X)).card =
      if ideal X then 2^(base X + bit f X) else 0) ∧
(∀ (b cap : Mask → Nat),
  (∀ f : Mask → Bool, ∃ t : Mask → Nat, (∀ A ∈ J, t A ≤ cap A) ∧
    ∀ X ∈ J, (J.filter (fun A => A ⊆ X)).sum t = b X + bit f X) →
  ∀ A ∈ J, slots A ≤ cap A)) := by
  decide +kernel
