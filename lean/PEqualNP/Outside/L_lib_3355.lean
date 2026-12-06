import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3355 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (a b : Nat), 2 ≤ a → a ≤ b →
  let r := b - a
  let J := r + min a (2*r)
  let s := b / J
  let v := b % J
  let answer := if a = b then Nat.choose (2*a) 2
    else (J-v) * Nat.choose (2*s) 2 + v * Nat.choose (2*s+2) 2
  let planted := fun (x : Fin a → Bool) (y : Fin b → Bool) =>
    ∃ c : Bool, (∀ u, x u = c) ∧ (∀ u, y u = !c)
  let ok := fun (E : Finset (Fin a × Fin b)) =>
    E.card = 2*b ∧ ∀ x y, ¬ planted x y → 2 ≤ (E.filter (fun e => x e.1 = y e.2)).card
  let failures := fun (E : Finset (Fin a × Fin b)) =>
    ((E.powersetCard 2).filter (fun F => ∃ x y, ¬ planted x y ∧
      ∀ e ∈ E \ F, x e.1 ≠ y e.2)).card
  (∀ E, ok E → answer ≤ failures E) ∧ (∃ E, ok E ∧ failures E = answer)) := by
  decide +kernel
