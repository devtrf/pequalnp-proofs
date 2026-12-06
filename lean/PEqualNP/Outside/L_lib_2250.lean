import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2250 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ b t : Nat, 0 < b → 3 ≤ t →
    let I := Fin (b*t)
    let W := Finset I
    let flip := fun (x : W) (i : I) => if i ∈ x then x.erase i else insert i x
    ∀ V : Finset W, V.card = 1+b*(2^t-1) →
      (∀ i : I, 2^(t-1) ≤ (V.filter (fun x => i ∉ x ∧ insert i x ∈ V)).card) →
      let d := fun (p : W) => ((Finset.univ : W).filter (fun i => flip p i ∈ V)).card / t
      let joints := V.filter (fun p => 2 ≤ d p)
      let price := t^2 * (∑ p ∈ V, (d p).choose 2)
      let C := fun (h : Nat) => ((I ⊕ Fin h) × Bool) × ((I ⊕ Fin h) × Bool)
      let sat := fun (h : Nat) (F : Finset (C h)) (x : W) (a : Fin h → Bool) =>
        let read := Sum.elim (fun i : I => decide (i ∈ x)) a
        ∀ c ∈ F, read c.1.1 ≠ c.1.2 ∨ read c.2.1 ≠ c.2.2
      let copies := fun (h : Nat) (F : Finset (C h)) (x : W) =>
        ((Finset.univ : Finset (Fin h → Bool)).filter (fun a => sat h F x a)).card
      (∀ U : Finset W, U ⊆ V →
        ((∀ (h : Nat) (F : Finset (C h)),
          (∀ x : W, 0 < copies h F x ↔ x ∈ V) →
          (∀ x ∈ U, copies h F x = 1) → price ≤ F.card) ↔ joints ⊆ U)) ∧
      ∀ p ∈ joints, ∃ F : Finset (C 1),
        (∀ x : W, copies 1 F x = if x = p then 2 else if x ∈ V then 1 else 0) ∧
        F.card < price ∧
        F.card + t^2 * (d p / 2) * (d p - d p / 2) ≤ price + t * d p) := by
  decide +kernel
