import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25483 : (∃ (r : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r true rules = true ∧
  ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ), 1 ≤ R → 1 ≤ C →
    (∀ u v : ℕ, u < v → v < R * C →
      (PEqualNP.UniformTemplate.adj m u v = true ↔
        ((v = u + 1 ∧ u % C + 1 < C) ∨
         v = u + C ∨
         (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
         (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) →
    PEqualNP.UniformTemplate.answer (R * C) r m rules = PEqualNP.UniformTemplate.threeCol (R * C) m) := by
  decide +kernel
