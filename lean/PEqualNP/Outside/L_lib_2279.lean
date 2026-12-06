import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2279 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let F := Fin 2 × Fin 2
let attainable := fun (seed : Bool) (k : Nat) (w : F → Int) =>
  let C := Nat → Nat → Fin 3
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let sign := fun (i : Nat) => if i < 18 ∨ (seed = true ∧ 28 ≤ i ∧ i < 31) then (1 : Int) else -1
  let B := k
  let L := 3*k
  let p := B+L
  let D := 9*k
  let mesh := fun (x y : Nat) => x % p ≤ B ∨ y % p ≤ B
  ∃ f : C, (f 0 0).val = 0 ∧
    (∀ x ≤ D, ∀ y ≤ D, mesh x y →
      (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < D → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
    (∀ i < D,
      step (f i 0) (f (i+1) 0) = sign (i/k) ∧
      step (f D i) (f D (i+1)) = sign (9+i/k) ∧
      step (f (D-i) D) (f (D-(i+1)) D) = sign (18+i/k) ∧
      step (f 0 (D-i)) (f 0 (D-(i+1))) = sign (27+i/k)) ∧
    ∀ q : F,
      let x := q.1.val*p+B
      let y := q.2.val*p+B
      (∑ i ∈ Finset.range L,
        (step (f (x+i) y) (f (x+i+1) y) + step (f (x+L) (y+i)) (f (x+L) (y+i+1)) -
        step (f (x+i) (y+L)) (f (x+i+1) (y+L)) - step (f x (y+i)) (f x (y+i+1)))) = 6*w q
let wire := fun k (x y : Int) => attainable false k (fun q =>
  if q = (0,1) then -x else if q = (1,1) then y else 0)
let triple := fun k (a b c : Int) => attainable true k (fun q =>
  if q = (0,1) then 0 else if q = (1,1) then a else if q = (0,0) then b else c)
∀ v e : Nat, ∀ ends : Fin e → Fin v × Fin v,
let C := Sum (Fin v) (Fin e × Fin 3)
let I := C × Fin 3
let Key := Sum (Fin v × Fin 3) (Fin e × Fin 3)
let key := fun i : I => Sum.elim
  (fun u : Fin v => (Sum.inl (u,i.2) : Key))
  (fun ec : Fin e × Fin 3 => if i.2 = 0 then Sum.inl ((ends ec.1).1,ec.2)
    else if i.2 = 1 then Sum.inl ((ends ec.1).2,ec.2) else Sum.inr ec) i.1
let read := fun (x : I → Int) (u : Fin v) (c : Fin 3) => x (Sum.inl u,c)
let good := fun (k : Nat) (w : Fin v → Fin 3 → Int) =>
  (∀ u c, 0 ≤ w u c) ∧ (∀ u, (∑ c, w u c) = (k : Int)) ∧
  ∀ j c, w (ends j).1 c + w (ends j).2 c ≤ (k : Int)
∃ next : Equiv.Perm I,
  (∀ i j : I, key i = key j ↔ ∃ t : Nat, (next^[t]) i = j) ∧
  let fits := fun (k : Nat) (x : I → Int) =>
    (∀ c : C, triple k (x (c,0)) (x (c,1)) (x (c,2))) ∧
    ∀ i : I, wire k (x i) (x (next i))
  (∀ k : Nat, 0 < k →
    (∀ x, fits k x → good k (read x)) ∧
    ∀ w, good k w → ∃! x, fits k x ∧ read x = w) ∧
  ((∃ x, fits 1 x) ↔ ∃ col : Fin v → Fin 3, ∀ j, col (ends j).1 ≠ col (ends j).2) ∧
  (∀ k : Nat, 2 ≤ k → ∃ x, fits k x)) := by
  decide +kernel
