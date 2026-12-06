import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26027 : (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [2, 12, 14], [4, 16, 18], [0, 20, 22], [4, 24, 26], [0, 18, 8], [4, 14, 6], [16, 10, 26], [12, 28, 10], [16, 24, 6], [8, 28, 30], [6, 26, 2], [8, 22, 4], [10, 30, 18], [20, 18, 2], [20, 32, 12], [18, 26, 12], [18, 32, 22]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl) := by
  decide +kernel
