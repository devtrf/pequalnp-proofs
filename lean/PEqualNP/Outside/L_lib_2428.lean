import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2428 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d h u : Nat), 0 < d → 2 ≤ h → ∀ part : Fin h → Fin d → Fin u,
  (∀ x y, Relation.ReflTransGen (fun i k => ∃ j, part j i = part j k) x y) →
  let deg := fun (j : Fin h) (i : Fin d) =>
    (Finset.univ.filter (fun k : Fin d => part j k = part j i)).card
  let coeff : ℚ := ∑ i : Fin d, (1 : ℚ) / (∏ j : Fin h, (deg j i : ℚ))
  let failure := fun (t : Nat) =>
    let S := Fin d × Fin t
    let all := Finset.univ.filter (fun w : Fin h → Equiv.Perm S =>
      ∀ j x, part j (w j x).1 = part j x.1)
    let bad := all.filter (fun w => ¬ ∀ x y,
      Relation.ReflTransGen (fun s v => ∃ j, w j s = v ∨ w j v = s) x y)
    (bad.card : ℚ) / (all.card : ℚ)
  ∃ (M T : Nat), 1 ≤ T ∧ ∀ t : Nat, T ≤ t →
    |failure t - coeff / (t : ℚ)^(h-1)| * (t : ℚ)^(2*(h-1)) ≤ (M : ℚ)) := by
  decide +kernel
