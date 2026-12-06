import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1850 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 3 ≤ n →
let V := Fin n
let Edge := V × V
let Mask := Finset V
let E := (Finset.univ : Finset Edge).filter (fun e => e.1 < e.2)
let m := E.card
let mass := fun (F : Finset Edge) (X : Mask) =>
  3^(m-F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)
let ans := fun (F : Finset Edge) (I O : Mask) =>
  (Finset.univ.filter (fun X => I ⊆ X ∧ Disjoint O X)).sum (mass F)
let W := 3 * 4^(m-1)
let S := (Finset.range (n-1)).sum (fun i =>
  ((Nat.choose (n-2) i : Nat) : ℚ) / (2 : ℚ)^(i*(n-2-i)))
∀ a b c : V, a < b → b < c →
let F := E.erase (a,b)
let G := E.erase (a,c)
let Z := ans F ∅ ∅
let gap := Nat.dist (ans F {a,b} ∅) (ans G {a,b} ∅)
Z = ans G ∅ ∅ ∧
(∀ I O : Mask, Disjoint I O → Nat.dist (ans F I O) (ans G I O) ≤ gap) ∧
(gap : ℚ) * (2 : ℚ)^n = (W : ℚ) * S ∧
Z ≤ 4 * 2^n * gap ∧ 2^n * gap ≤ 2 * Z) := by
  decide +kernel
