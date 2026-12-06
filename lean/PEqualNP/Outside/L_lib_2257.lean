import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2257 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let attainable := fun (s b l : Nat) (word : Nat → Bool) (k : Nat) (w : (Fin s × Fin s) → Int) =>
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let d := s*(b+l)+b
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let sign := fun i => if word i then (1 : Int) else -1
  let B := k*b
  let L := k*l
  let p := B+L
  let D := k*d
  let mesh := fun (x y : Nat) => x % p ≤ B ∨ y % p ≤ B
  ∃ f : C, (f 0 0).val = 0 ∧
    (∀ x ≤ D, ∀ y ≤ D, mesh x y →
      (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < D → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
    (∀ i < D,
      step (f i 0) (f (i+1) 0) = sign (i/k) ∧
      step (f D i) (f D (i+1)) = sign (d+i/k) ∧
      step (f (D-i) D) (f (D-(i+1)) D) = sign (2*d+i/k) ∧
      step (f 0 (D-i)) (f 0 (D-(i+1))) = sign (3*d+i/k)) ∧
    ∀ q : F,
      let x := q.1.val*p+B
      let y := q.2.val*p+B
      (∑ i ∈ Finset.range L,
        (step (f (x+i) y) (f (x+i+1) y) + step (f (x+L) (y+i)) (f (x+L) (y+i+1)) -
        step (f (x+i) (y+L)) (f (x+i+1) (y+L)) - step (f x (y+i)) (f x (y+i+1)))) = 6*w q
∀ m n : Nat, ∀ sides bands holes : Fin m → Nat,
(∀ t, 2 ≤ sides t ∧ 0 < bands t ∧ 2 ≤ holes t) →
let F := fun t : Fin m => Fin (sides t) × Fin (sides t)
let Port := (t : Fin m) × F t
∀ (rim : Fin m → Nat → Bool) (label : Port → Option (Fin n)) (pos : Port → Bool),
(∀ j, ((Finset.univ : Finset Port).filter (fun a => label a = some j)).card ≤ 2) →
let fits := fun k : Nat => ∃ x : Fin n → Int, ∀ t,
  attainable (sides t) (bands t) (holes t) (rim t) k (fun q =>
    (label ⟨t,q⟩).elim 0 (fun j => if pos ⟨t,q⟩ then x j else -x j))
let oriented := ∃ flip : Fin m → Bool, ∀ a b : Port, a ≠ b → ∀ j,
  label a = some j → label b = some j →
    ((pos a = flip a.1) ↔ (pos b ≠ flip b.1))
((∃ k, 0 < k ∧ fits k) ↔ fits 6) ∧
  (oriented → ((∃ k, 0 < k ∧ fits k) ↔ fits 3))) := by
  decide +kernel
