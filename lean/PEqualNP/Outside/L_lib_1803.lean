import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1803 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (h s : Nat), 0 < s → ∀ len : Fin h → Nat,
let Word := (j : Fin h) → Fin (len j + 1)
let Pins := Finset (Fin h × Nat)
let Probe := Pins × Pins
∀ W : Finset Word,
let fits := fun (f : Word → Nat) =>
  let supp := Finset.univ.filter (fun x => f x ≠ 0)
  supp ⊆ W ∧ supp.card ≤ s
let legal := fun (a : Probe) =>
  Disjoint a.1 a.2 ∧ ∀ u ∈ a.1 ∪ a.2, 0 < u.2 ∧ u.2 ≤ len u.1
let hit := fun (a : Probe) (x : Word) =>
  (∀ u ∈ a.1, u.2 ≤ (x u.1).val) ∧ (∀ u ∈ a.2, (x u.1).val < u.2)
let ans := fun (f : Word → Nat) (a : Probe) => (Finset.univ.filter (hit a)).sum f
let trace := fun (ask : List Nat → Probe) (f : Word → Nat) (z : List Nat) =>
  ∀ i : Fin z.length, z.get i = ans f (ask (z.take i.val))
let recovers := fun (K : Nat) (ask : List Nat → Probe) (out : List Nat → Word → Nat) =>
  ∀ f, fits f →
    (∃ z : List Nat, z.length = K ∧ trace ask f z) ∧
    (∀ z : List Nat, z.length = K → trace ask f z → out z = f)
let w := min h (1 + Nat.log2 s)
let L := (Finset.univ : Finset (Fin h)).sum
  (fun j => if len j = 0 then 0 else 1 + Nat.log2 (len j))
let D := s*L
(∃ ask out, (∀ z, legal (ask z) ∧ ((ask z).1 ∪ (ask z).2).card ≤ w) ∧
  recovers (1+D) ask out) ∧
(∃ ask out, (∀ z, legal (ask z) ∧ (ask z).2 = ∅ ∧ (ask z).1.card ≤ w) ∧
  recovers (1+2^(min (h-1) (Nat.log2 s))*D) ask out) ∧
(∀ (K : Nat) ask out, recovers K ask out → ∀ a : Nat,
  a ≤ s → Nat.choose W.card a ≤ (a+1)^K)) := by
  decide +kernel
