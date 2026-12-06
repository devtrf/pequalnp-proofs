import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26038 : (∃ (Cl : List (List ℕ)),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  (∀ c : ℕ, c < m → ((len c = 2 ∨ len c = 3) ∧
     (∀ p : ℕ, p < len c → (lit c p / 2 < 7 ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) ∧
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ∧
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) ∧
  17 ≤ m) := by
  decide +kernel
