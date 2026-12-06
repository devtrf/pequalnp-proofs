import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1790 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p s : Nat), 0 < s → ∀ P : Fin p → Fin p → Prop,
(∀ i, ¬ P i i) → (∀ i j k, P i j → P j k → P i k) →
let Mask := Finset (Fin p)
let Probe := Mask × Mask
let anti := fun (A : Mask) => ∀ i ∈ A, ∀ j ∈ A, ¬ P i j
let ants := Finset.univ.filter anti
let width := ants.sup (fun A => A.card)
let w := min width (1 + Nat.log2 s)
let K := 1 + (Finset.range p).sum (fun i => min s (2^i))
let legal := fun (u : Nat) (a : Probe) => Disjoint a.1 a.2 ∧ (a.1 ∪ a.2).card ≤ u
let ans := fun (f : Mask → Nat) (a : Probe) =>
  (Finset.univ.filter (fun X => a.1 ⊆ X ∧ Disjoint a.2 X)).sum f
let sparse := fun (f : Mask → Nat) =>
  (Finset.univ.filter (fun X => f X ≠ 0)).card ≤ s ∧
  ∀ X, f X ≠ 0 → ∀ j ∈ X, ∀ i, P i j → i ∈ X
let trace := fun (ask : List Nat → Mask) (f : Mask → Nat) (h : List Nat) =>
  ∀ i : Fin h.length, h.get i = ans f (ask (h.take i.val), ∅)
(K ≤ 1 + p*s ∧
  ∃ (ask : List Nat → Mask) (decode : List Nat → Mask → Nat),
    (∀ h, (ask h).card ≤ w) ∧ ∀ f, sparse f →
    (∃ h : List Nat, h.length = K ∧ trace ask f h) ∧
    (∀ h : List Nat, h.length = K → trace ask f h → decode h = f)) ∧
(∀ u : Nat, u < w → ∃ f g : Mask → Nat, sparse f ∧ sparse g ∧ f ≠ g ∧
  ∀ a : Probe, legal u a → ans f a = ans g a) ∧
(0 < w → ∀ Q : Finset Probe, (∀ a ∈ Q, legal w a) →
  (∀ f g : Mask → Nat, sparse f → sparse g → (∀ a ∈ Q, ans f a = ans g a) → f = g) →
  (∀ A ∈ ants, A.card = w → ∃ a ∈ Q, a.1 ∪ a.2 = A) ∧
  (ants.filter (fun A => A.card = w)).card ≤ Q.card)) := by
  decide +kernel
