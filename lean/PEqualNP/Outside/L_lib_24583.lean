import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24583 : (∀ (m : ℕ) (T : Finset (Fin (m + 1))),
  let A : Fin 3 × Fin 3 × Fin (m + 1) → Fin 3 × Fin 3 × Fin (m + 1) → Bool := fun x y =>
    decide ((x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1) ∨
      (x = (0, 0, 0) ∧ y = (0, 1, 0)) ∨ (x = (0, 1, 0) ∧ y = (0, 0, 0)));
  let f : (Fin 3 × Fin 3 × Fin (m + 1) → Fin 3) → ℕ := fun d =>
    (Finset.univ.filter (fun e : (Fin 3 × Fin 3 × Fin (m + 1)) × (Fin 3 × Fin 3 × Fin (m + 1)) =>
      A e.1 e.2 = true ∧ d e.1 = d e.2)).card;
  f (fun x => if x.1 = 0 ∧ x.2.1 = 0 then 1
      else if x.1 = 1 ∧ x.2.1 = 1 ∧ x.2.2 ∈ T then 0 else x.1) =
    4 * (m + 1) * (m + 1)) := by
  decide +kernel
