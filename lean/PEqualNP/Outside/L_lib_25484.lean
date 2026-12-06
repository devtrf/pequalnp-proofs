import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25484 : ((∃ (r : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r true rules = true ∧
  ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ), 1 ≤ R → 1 ≤ C →
    (∀ u v : ℕ, u < v → v < R * C →
      (PEqualNP.UniformTemplate.adj m u v = true ↔
        ((v = u + 1 ∧ u % C + 1 < C) ∨
         v = u + C ∨
         (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
         (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) →
    PEqualNP.UniformTemplate.answer (R * C) r m rules = PEqualNP.UniformTemplate.threeCol (R * C) m) →
∃ (r2 : ℕ) (rules2 : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r2 true rules2 = true ∧
  ∀ N : ℕ, PEqualNP.UniformTemplate.rightTo N r2 rules2 = true) := by
  decide +kernel
