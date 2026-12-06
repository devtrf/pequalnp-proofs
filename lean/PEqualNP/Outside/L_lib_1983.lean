import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1983 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, 2 ≤ k →
let I := Fin k
let Order := Equiv.Perm I
let Mask := Finset I
let Pin := I → Option Bool
let Out := Option Mask
let good := fun (π : Order) (u : Pin) (A : Mask) =>
  (∀ x, u x = none ∨ u x = some (decide (x ∈ A))) ∧
  ∀ x ∈ A, ∀ y : I, π y ≤ π x → y ∈ A
let gives := fun (π : Order) (u : Pin) (o : Out) =>
  o.elim (¬ ∃ A, good π u A) (fun A => good π u A)
let near := fun (π τ : Order) => ∃ a b : I,
  (π a).val + 1 = (π b).val ∧ τ a = π b ∧ τ b = π a ∧
  ∀ z, z ≠ a → z ≠ b → τ z = π z
∀ u : Pin,
let a := ((Finset.univ : Finset I).filter (fun x => u x = some true)).card
let b := ((Finset.univ : Finset I).filter (fun x => u x = some false)).card
let clash := fun (π τ : Order) => ¬ ∃ o, gives π u o ∧ gives τ u o
let D := ((Finset.univ : Finset (Order × Order)).filter (fun v =>
  near v.1 v.2 ∧ (∃ A, good v.1 u A) ∧ clash v.1 v.2)).card
(∀ π τ, near π τ → (clash π τ ↔ ((∃ A, good π u A) ↔ ¬ ∃ A, good τ u A))) ∧
((a = 0 ∨ b = 0) → D = 0) ∧
(0 < a → 0 < b → k * Nat.choose (a+b) a * D = Nat.factorial k * (a+b))) := by
  decide +kernel
