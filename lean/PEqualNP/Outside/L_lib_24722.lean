import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24722 : (∀ n m : ℕ, 1 ≤ n →
  ((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)) ∈ ({w : List Bool | ∃ n' : ℕ, w.length = n' * n' ∧ ∃ c : ℕ → Fin 3, ∀ i j : ℕ, i < n' → j < n' → w.getD (i * n' + j) false = true → c i ≠ c j} : Language Bool) ↔ PEqualNP.UniformTemplate.threeCol n m = true)) := by
  decide +kernel
