import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3012 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let Edge := fun n : Nat => {ij : Fin n × Fin n // ij.1 < ij.2}
let deg := fun {n : Nat} (H : Finset (Edge n)) (v : Fin n) =>
  (H.filter (fun e => e.val.1 = v ∨ e.val.2 = v)).card
let fit := fun {n : Nat} (H R : Finset (Edge n)) (g : Fin n → Fin 3) =>
  ∃ f : Fin n → Fin 3, (∀ v, 3 < deg H v → f v = g v) ∧
    ∀ e ∈ H, e ∉ R → f e.val.1 ≠ f e.val.2
(∀ (n : Nat) (H : Finset (Edge n)),
  let p := ∑ v : Fin n, (deg H v - 3)
  ∃ (F B : Finset (Finset (Edge n))) (need : (Fin n → Fin 3) → Finset (Finset (Edge n))),
    Disjoint F B ∧ 4*F.card ≤ n ∧ (∀ Q ∈ F, Q.card = 6) ∧ B.card ≤ 2*p ∧
    (∀ Q ∈ F ∪ B, Q.Nonempty ∧ Q ⊆ H) ∧
    (∀ Q ∈ F ∪ B, ∀ U ∈ F ∪ B, Q ≠ U → Disjoint Q U) ∧
    (∀ g, need g ⊆ B) ∧
    (∀ g h, (∀ v, 3 < deg H v → g v = h v) → need g = need h) ∧
    ∀ R ⊆ H, ∀ g, fit H R g ↔ ∀ Q ∈ F ∪ need g, ¬ Disjoint Q R) ∧
(∀ p : Nat, 5 ≤ p → ∃ H : Finset (Edge p), (∀ v, deg H v = 4) ∧
  ∀ B : Finset (Finset (Edge p)),
    (∀ R ⊆ H, ∀ R' ⊆ H, (∀ Q ∈ B, Disjoint Q R ↔ Disjoint Q R') →
      ∀ g, fit H R g ↔ fit H R' g) → 2*p ≤ B.card)) := by
  decide +kernel
