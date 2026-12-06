import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1802 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p r b : Nat), 0 < r → r ≤ b → b ≤ p →
let Mask := Finset (Fin p)
let Probe := Mask × Mask
let pins := fun (a : Probe) => (a.1 ∪ a.2).card
let ok := fun (a : Probe) => Disjoint a.1 a.2
let ans := fun (f : Mask → Nat) (a : Probe) =>
  (Finset.univ.filter (fun X => a.1 ⊆ X ∧ Disjoint a.2 X)).sum f
let sparse := fun (f : Mask → Nat) => (Finset.univ.filter (fun X => f X ≠ 0)).card ≤ 2^(r-1)
let ambiguous := fun (f g : Mask → Nat) => sparse f ∧ sparse g ∧ f ≠ g ∧
  ∀ a : Probe, ok a → pins a < r → ans f a = ans g a
let protects := fun (N : Nat) (S : Fin N → Probe) (d : Nat) =>
  ∀ f g : Mask → Nat, ambiguous f g →
    d ≤ (Finset.univ.filter (fun i => ans f (S i) ≠ ans g (S i))).card
let k := min b (2*r-1)
let B := Nat.choose p k * 2^k
let H := Nat.choose (p-r) (k-r) * 2^r
(∀ (N d : Nat) (S : Fin N → Probe), (∀ i, ok (S i) ∧ pins (S i) ≤ b) →
  protects N S d → d*B ≤ N*H) ∧
(∀ m : Nat, ∃ S : Fin (m*B) → Probe,
  (∀ i, ok (S i) ∧ pins (S i) = k) ∧
  (∀ a : Probe, ok a → pins a = k → (Finset.univ.filter (fun i => S i = a)).card = m) ∧
  protects (m*B) S (m*H)) ∧
(∀ (N d : Nat) (S : Fin N → Probe), (∀ i, ok (S i) ∧ pins (S i) ≤ b) →
  protects N S d → d*B = N*H →
  ∀ i, pins (S i) = k ∨ (2*r ≤ b ∧ pins (S i) = 2*r))) := by
  decide +kernel
