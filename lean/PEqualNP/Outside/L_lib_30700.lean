import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_30700 : (∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 4 true rules = true ∧
  ∀ r : ℕ, 1 ≤ r →
    ∃ (n m m' : ℕ), 1 ≤ n ∧
      PEqualNP.UniformTemplate.threeCol n m = true ∧ PEqualNP.UniformTemplate.threeCol n m' = false ∧
      (∀ (σ : Fin n ≃ Fin n) (m2 : ℕ),
        (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m2 u.val v.val = PEqualNP.UniformTemplate.adj m (σ u).val (σ v).val) → PEqualNP.UniformTemplate.answer n 4 m2 rules = true) ∧
      (∀ (σ : Fin n ≃ Fin n) (m2 : ℕ),
        (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m2 u.val v.val = PEqualNP.UniformTemplate.adj m' (σ u).val (σ v).val) → PEqualNP.UniformTemplate.answer n 4 m2 rules = false) ∧
      (∀ (σ τ : Fin n ≃ Fin n) (m2 m3 : ℕ) (L : List PEqualNP.UniformTemplate.Rule),
        (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m2 u.val v.val = PEqualNP.UniformTemplate.adj m (σ u).val (σ v).val) →
        (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m3 u.val v.val = PEqualNP.UniformTemplate.adj m' (τ u).val (τ v).val) →
        PEqualNP.UniformTemplate.WellFormed r false L = true → PEqualNP.UniformTemplate.answer n r m2 L = PEqualNP.UniformTemplate.answer n r m3 L) ∧
      (∃ L : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed (24 * r + 47) false L = true ∧
        (∀ (σ : Fin n ≃ Fin n) (m2 : ℕ),
          (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m2 u.val v.val = PEqualNP.UniformTemplate.adj m (σ u).val (σ v).val) → PEqualNP.UniformTemplate.answer n (24 * r + 47) m2 L = true) ∧
        (∀ (σ : Fin n ≃ Fin n) (m2 : ℕ),
          (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m2 u.val v.val = PEqualNP.UniformTemplate.adj m' (σ u).val (σ v).val) → PEqualNP.UniformTemplate.answer n (24 * r + 47) m2 L = false))) := by
  decide +kernel
