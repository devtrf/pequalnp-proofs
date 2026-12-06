import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1804 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k m : Nat) (A B : Fin k → Fin m → Fin 3),
  let count := fun (M : Fin k → Fin m → Fin 3) (x : Fin k → Fin 3) =>
    (Finset.univ.filter (fun s : Fin m → Bool =>
      ∀ i, (∑ j : Fin m, if s j then M i j else -M i j) = x i)).card
  let zeros := fun (M : Fin k → Fin m → Fin 3) (h : Fin k → Fin 3) =>
    (Finset.univ.filter (fun j => (∑ i : Fin k, h i * M i j) = 0)).card
  (∀ t : Nat,
    (∀ x, count A x % 2^t = count B x % 2^t) ↔
      ∀ h, min t (zeros A h) = min t (zeros B h)) ∧
  ((∀ x, count A x = count B x) ↔
    ∃ (π : Equiv.Perm (Fin m)) (keep : Fin m → Bool),
      ∀ i j, A i j = if keep j then B i (π j) else -B i (π j))) := by
  decide +kernel
