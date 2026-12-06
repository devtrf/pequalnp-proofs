import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1609 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let faithful := fun {a q k m : Nat} (score : (Fin a → Fin q) → Int) (s L : Nat)
    (bank kept : Fin m → Finset (Fin a → Fin k)) =>
  (∀ i, kept i ⊆ bank i) ∧
  ∀ (c : Fin k → Fin q) (D : Finset (Fin k)) (E : Finset (Fin m)), D.card ≤ s →
    let hits := fun (B : Fin m → Finset (Fin a → Fin k)) =>
      (Finset.univ.filter (fun i : Fin m => i ∉ E ∧
        ∃ t ∈ B i, (∀ j, t j ∉ D) ∧ score (fun j => c (t j)) ≠ 0)).card
    min (L-E.card) (hits bank) = min (L-E.card) (hits kept)
∀ a d : Nat, d ≤ a →
(∀ (q k m s L : Nat) (base : Fin q) (score : (Fin a → Fin q) → Int),
  (∀ (w : Fin a → Fin q) (S : Finset (Fin a)), d < S.card →
    (∑ U ∈ S.powerset, (-1 : Int)^(S.card-U.card) *
      score (fun j => if j ∈ U then w j else base)) = 0) →
  ∀ bank : Fin m → Finset (Fin a → Fin k), ∃ kept : Fin m → Finset (Fin a → Fin k),
    faithful score s L bank kept ∧
    (∑ i, (kept i).card) ≤ L * min (k^a)
      (Nat.choose a d * k^d * Nat.choose (s+(a-d)) (a-d))) ∧
∀ n s L : Nat,
  let b := a-d
  let k := d*n+b+s
  let score := fun (w : Fin a → Fin 2) =>
    if ∀ j : Fin a, j.val < d → w j = 1 then (1 : Int) else 0
  ∃ bank : Fin L → Finset (Fin a → Fin k),
    ∀ kept : Fin L → Finset (Fin a → Fin k), faithful score s L bank kept →
      L * n^d * Nat.choose (s+b) b ≤ ∑ i, (kept i).card) := by
  decide +kernel
