import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2524 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let K := FractionRing (Polynomial ℚ)
let inc := algebraMap (Polynomial ℚ) K
let ord := fun (u : K) (v : Int) =>
  ∃ p q : Polynomial ℚ, p.eval 0 ≠ 0 ∧ q.eval 0 ≠ 0 ∧
    u * inc q = (inc Polynomial.X)^v * inc p
∀ t : Nat,
  let minor := fun (b x : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K) =>
    let diff := Finset.univ.filter (fun i : Fin t => x i ≠ b i)
    let use := fun a : Option (Fin t) => a.elim (diff.card % 2 = 1) (fun i => i ∈ diff)
    Matrix.det (A.submatrix (fun i : {u // use u} => i.val) (fun i : {v // use v} => i.val))
  ∀ (b : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K),
  (∀ i j, A i j = -A j i) →
  ∀ (x y : Fin t → Bool) (u v : Int),
  ord (minor b x A) (2*u) → ord (minor b y A) (2*v) →
  let diff := Finset.univ.filter (fun i : Fin t => x i ≠ y i)
  let D := Finset.univ.filter (fun i : Option (Fin t) =>
    i.elim (diff.card % 2 = 1) (fun j => j ∈ diff))
  ∀ i ∈ D, ∃ j ∈ D, j ≠ i ∧ ∃ u' v' : Int,
    let toggle := fun (w : Fin t → Bool) (a : Fin t) =>
      if some a = i ∨ some a = j then !(w a) else w a
    ord (minor b (toggle x) A) (2*u') ∧ ord (minor b (toggle y) A) (2*v') ∧
    u'+v' ≤ u+v) := by
  decide +kernel
