import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25886 : (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [2, 6, 8], [4, 10, 12], [2, 14, 10], [0, 16, 18], [4, 20, 22], [0, 24, 26], [0, 12, 28], [2, 30, 32], [4, 8, 34], [2, 18, 36], [2, 38, 40], [4, 32, 42], [4, 40, 44], [46, 48, 18], [10, 50, 34], [46, 22, 52], [6, 38, 54], [46, 34, 56], [10, 32, 44], [6, 52, 50], [46, 44, 2], [6, 56, 4], [58, 20, 60], [48, 24, 62], [48, 60, 56], [14, 38, 64], [58, 66, 44], [16, 68, 28], [16, 42, 62], [26, 70, 36], [20, 54, 68], [20, 66, 24], [62, 70, 40], [68, 12, 56], [62, 18, 50], [62, 38, 4], [68, 34, 30], [62, 56, 72], [36, 64, 22], [54, 50, 44], [54, 66, 12], [54, 64, 48], [74, 30, 4], [24, 60, 6], [74, 38, 10], [24, 34, 18], [12, 22, 6], [30, 18, 10], [8, 72, 46], [8, 66, 22], [12, 34, 14], [30, 56, 20], [72, 64, 34], [60, 44, 62]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 57) := by
  decide +kernel
