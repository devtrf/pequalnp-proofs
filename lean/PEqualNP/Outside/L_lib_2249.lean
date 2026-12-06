import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2249 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ b t : Nat, 0 < b → 1 ≤ t →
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
      ∀ (h : Nat) (F : Finset (C h)), (∀ x : W, (∃ a, sat h F x a) ↔ x ∈ V) →
        (∀ p ∈ joints, ∃! a, sat h F p a) →
        let code := Bool ⊕ (I × Bool)
        let val := fun (x : W) => Sum.elim (fun c : Bool => c)
          (fun l : I × Bool => decide (l.1 ∈ x) == l.2)
        (∃ s : Fin h → code, ∀ x : W, sat h F x (fun j => val x (s j)) ↔ x ∈ V) ∧
        price ≤ F.card) := by
  decide +kernel
