import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2760 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (k t M : Nat), 2 ≤ M →
    let J := Fin (t+1)
    let B := Finset (Fin k)
    ∀ (par : J → J) (home : Fin k → J) (F : B → Nat),
      par 0 = 0 → (∀ i, i ≠ 0 → par i < i) →
      let below := fun i : J => (Finset.univ : B).filter (fun j =>
        ∃ m : Nat, (par^[m]) (home j) = i)
      let entry := fun (i : J) (X Y : B) => F ((X ∩ below i) ∪ (Y \ below i))
      ∀ slots : J → Nat, slots 0 = 1 → (∀ i, 0 < slots i) →
        let S := (i : J) → Fin (slots i)
        (∀ i, i ≠ 0 → ∃ A C : Fin (slots i) → B → Nat,
          ∀ X Y, entry i X Y % M = (∑ b, A b X * C b Y) % M) ↔
        ∃ T : J → B → S → Nat,
          (∀ i X s, T i X s < M) ∧
          (∀ i X Y s v, (∀ j, home j = i → (j ∈ X ↔ j ∈ Y)) →
            (∀ e, e ≠ 0 → (i = e ∨ par e = i) → s e = v e) →
            T i X s = T i Y v) ∧
          ∀ X, F X % M = (∑ s : S, ∏ i : J, T i X s) % M) := by
  decide +kernel
