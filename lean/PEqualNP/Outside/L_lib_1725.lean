import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1725 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let Mask := Finset (Fin p)
let diff := fun (X Y : Mask) => (X \ Y) ∪ (Y \ X)
let host := fun (Doubled : Finset Mask) (budget : Nat) =>
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
    Function.Injective s ∧ (∀ i, w (s i) = a i) ∧ (∀ e ∈ G, e.1 < e.2) ∧
    (∃ D S : Finset (Fin n), D.card ≤ budget ∧ ∀ e ∈ G,
      e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ X : Mask,
      let hit := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        hit C ∧ Finset.univ.filter (fun i => s i ∉ C) = X ∧
        ∀ T, hit T → C.sum w ≤ T.sum w)).card = if X ∈ Doubled then 2 else 1
let faces := fun (Doubled : Finset Mask) =>
  ∃ (flip : Mask) (up down : Option Mask), ∀ X : Mask,
    let Y := diff X flip
    let U := up.elim False (fun A => A ⊆ Y)
    let L := down.elim False (fun B => Disjoint B Y)
    (X ∈ Doubled ↔ U ∨ L) ∧ ¬ (U ∧ L)
(∀ Doubled, host Doubled 0 ↔ faces Doubled) ∧
(∀ X Y : Mask, X ≠ Y → ∀ d : Nat,
  host {X,Y} d ↔ (diff X Y).card = 1 ∨ (diff X Y).card = p ∨ 0 < d)) := by
  decide +kernel
