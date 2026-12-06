import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2002 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k n : Nat, 8 ≤ k →
let V := Fin k
let Order := Equiv.Perm V
let A := Finset V
let Cut := Fin (k+1)
let pref := fun (π : Order) (l : Cut) => (Finset.univ : A).filter (fun x => (π x).val < l.val)
let Pin := Option (V × Bool)
let fits := fun (u : Pin) (X : A) => u.elim True (fun v => decide (v.1 ∈ X) = v.2)
let valid := fun h u => (Finset.univ : Finset Cut).filter (fun l => fits u (pref h l))
let P := fun h u (X : A) =>
  (((valid h u).filter (fun l => pref h l = X)).card : ℚ) / ((valid h u).card : ℚ)
let Trace := Fin n → A
let Plan := Fin n → Trace → Pin
let causal := fun (f : Plan) => ∀ (i : Fin n) (s t : Trace),
  (∀ j : Fin n, j < i → s j = t j) → f i s = f i t
let score := fun (f : Plan) (g : Trace → Order) (π : Order) =>
  ((Finset.univ : Finset Trace).filter (fun t => g t = π)).sum
    (fun t => Finset.univ.prod (fun i => P π (f i t) (t i)))
∀ ε : ℚ, 0 ≤ ε → ε < 1/2 →
let adaptive := ∃ (m : Nat) (w : Fin m → ℚ) (f : Fin m → Plan) (g : Fin m → Trace → Order),
  (∀ h, 0 ≤ w h ∧ causal (f h)) ∧ Finset.univ.sum w = 1 ∧
  ∀ π, 1-ε ≤ Finset.univ.sum (fun h => w h * score (f h) (g h) π)
let passive := ∃ g, ∀ π, 1-ε ≤ score (fun _ _ => none) g π
let d := k/4
let μ := (d : ℚ) * (1-1/(d : ℚ))^(2*n)
(adaptive → (1-2*ε)*μ ≤ 2*ε) ∧
(((k-1 : Nat) : ℚ) * ((k : ℚ)/((k : ℚ)+1))^n ≤ ε → passive)) := by
  decide +kernel
