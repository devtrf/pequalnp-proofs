import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1866 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p d : Nat),
let V := Fin p
let Edge := V × V
let Mask := Finset V
let edges := (Finset.univ : Finset Edge).filter (fun e => e.1 < e.2)
∀ M ⊆ edges, (∀ v : V, (M.filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ d) →
∀ F ⊆ M, ∀ e ∈ M, ∀ I O : Mask, Disjoint I O →
let free := (Finset.univ : Mask) \ (I ∪ O)
e.1 ∈ free → e.2 ∈ free →
let mass : Finset Edge → Mask → Nat := fun (B : Finset Edge) (X : Mask) =>
  3^(M.card-B.card) * B.prod (fun a => if (a.1 ∈ X ↔ a.2 ∈ X) then 4 else 2)
let cell : Finset Edge → Bool → Bool → Nat := fun (B : Finset Edge) (i j : Bool) =>
  (Finset.univ.filter (fun X : Mask => I ⊆ X ∧ Disjoint O X ∧
    (e.1 ∈ X ↔ i = true) ∧ (e.2 ∈ X ↔ j = true))).sum (mass B)
let same := fun B => cell B true true * cell B false false
let opp := fun B => cell B true false * cell B false true
let R := F.erase e
let cut := fun (T : Mask) => ∃ U ⊆ T, e.1 ∈ U ∧ e.2 ∉ U ∧
  ∀ a ∈ R, a.1 ∈ T → a.2 ∈ T → (a.1 ∈ U ↔ a.2 ∈ U)
let factor : Nat := if e ∈ F then 4 else 1
let Z := cell R true true + cell R false false + cell R true false + cell R false true
factor * opp F ≤ same F ∧
(same F = factor * opp F ↔ cut free) ∧
(∀ T ⊆ free, e.1 ∈ T → e.2 ∈ T → ¬cut T →
  Z^2 ≤ 2^T.card * (1+2^d)^(2*T.card) * (same R - opp R)) ∧
(cut free → ∀ y : Bool → Bool → ℚ,
  (∀ i j, (6 : ℚ)/7 * (cell F i j : ℚ) ≤ y i j ∧
    y i j ≤ (7 : ℚ)/6 * (cell F i j : ℚ)) →
  (e ∈ F ↔ 2*y true false*y false true < y true true*y false false))) := by
  decide +kernel
