import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25966 : (∀ (Cl : List (List ℕ)),
  Cl = [[3, 4, 0], [2, 5, 0], [2, 4, 6], [3, 5, 8], [11, 12, 6], [10, 13, 9], [10, 12, 14], [11, 13, 16], [19, 20, 14], [18, 21, 17], [18, 20, 22], [19, 21, 24], [27, 28, 22], [26, 29, 25], [26, 28, 30], [27, 29, 32], [35, 36, 30], [34, 37, 33], [34, 36, 38], [35, 37, 40], [43, 44, 38], [42, 45, 41], [42, 44, 46], [43, 45, 48], [51, 52, 46], [50, 53, 49], [50, 52, 54], [51, 53, 56], [59, 60, 54], [58, 61, 57], [58, 60, 62], [59, 61, 62]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  minl Cl) := by
  decide +kernel
