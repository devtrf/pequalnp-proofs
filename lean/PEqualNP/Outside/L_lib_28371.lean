import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28371 : (∀ (F : List (List (ℕ × Bool))) (V : ℕ) (N : List (List ℕ)),
  let M : ℕ := F.length
  (∀ c ∈ F, ∀ l ∈ c, l.1 < V) →
  (∀ x y : ℕ, y ∈ N.getD x [] ↔
     ((x < V ∧ ∃ s : Bool, y = V + M + (2 * x + (if s then 1 else 0)) * (M + 1)) ∨
      (∃ j v : ℕ, ∃ s : Bool, j < M ∧ x = V + j ∧ (v, s) ∈ F.getD j [] ∧
         y = V + M + (2 * v + (if s then 1 else 0)) * (M + 1) + j) ∨
      (∃ v j : ℕ, ∃ s : Bool, v < V ∧ j ≤ M ∧ x = V + M + (2 * v + (if s then 1 else 0)) * (M + 1) + j ∧
         ((j < M ∧ y = x + 1) ∨ (j = M ∧ y = v) ∨ (j < M ∧ (v, s) ∈ F.getD j [] ∧ y = V + j))))) →
  ((∃ W : ℕ → ℕ → ℕ,
      (∀ a : ℕ, a < V + M → W a 0 = a) ∧
      (∀ a i : ℕ, a < V + M → W a (i + 1) ∈ N.getD (W a i) []) ∧
      (∀ a b i j : ℕ, a < V + M → b < V + M → a ≠ b → W a i ≠ W b j)) ↔
   (∃ σ : ℕ → Bool, ∀ c ∈ F, ∃ l ∈ c, σ l.1 = l.2))) := by
  decide +kernel
