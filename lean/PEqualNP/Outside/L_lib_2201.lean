import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2201 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k b q : ℕ, 0 < b →
  let l := 3*q+2
  let p := b+l
  let D := (3*k)*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin (3*k) × Fin (3*k)
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let move := fun (w : V) (i j a : F) =>
    w a - (if a = i then 1 else 0) + (if a = j then 1 else 0)
  ∀ (r : ℕ) (U : Fin r → Set V),
    (∀ h x y, x ∈ U h → y ∈ U h → ∀ i, y i < x i →
      ∃ j, x j < y j ∧ move x i j ∈ U h ∧ move y j i ∈ U h) →
    (∀ w, fits w ↔ ∃ h, w ∈ U h) → 2^(k*k) ≤ r) := by
  decide +kernel
