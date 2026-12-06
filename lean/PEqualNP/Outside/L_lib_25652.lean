import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25652 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let box := fun (d : Nat) (s : Fin d → Nat) => (j : Fin d) → Fin (s j+1)
let fits := fun {n d k : Nat} {s : Fin d → Nat} (p : Fin k → Fin (n+3) × box d s)
    (L : Fin k → Fin 3 → Bool) (c : Fin (n+3) → box d s → Fin 3) =>
  (∀ x y, c x y ≠ c (x+1) y) ∧
  (∀ x u v, (∑ j : Fin d, Nat.dist (u j).val (v j).val) = 1 → c x u ≠ c x v) ∧
  ∀ i, L i (c (p i).1 (p i).2) = true
let drift := fun {n d : Nat} {s : Fin d → Nat} (c : Fin (n+3) → box d s → Fin 3) =>
  ∑ x : Fin (n+3), if c (x+1) (fun _ => 0) = c x (fun _ => 0) + 1 then (1 : Int) else -1
let covers := fun (k parity bound : Nat) => ∀ (n d : Nat) (s : Fin d → Nat)
    (p : Fin k → Fin (n+3) × box d s) (L : Fin k → Fin 3 → Bool),
    (n+3)%2 = parity → (∃ c, fits p L c) →
    ∃ c, fits p L c ∧ (drift (n := n) (s := s) c).natAbs ≤ bound
∀ (k bound : Nat) (parity : Fin 2),
  covers k parity.val bound ↔
    (if parity.val = 0 then 6*(k/3) else 3+6*((2*k-3)/6)) ≤ bound) := by
  decide +kernel
