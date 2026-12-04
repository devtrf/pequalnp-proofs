import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_19970 : ((∀ f1 f2 : ZMod 3,
  (f1 = f2 → (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 => p.1 ≠ f1 ∧ p.2 ≠ f2 ∧ p.1 ≠ p.2)).card = 2) ∧
  (f1 ≠ f2 → (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 => p.1 ≠ f1 ∧ p.2 ≠ f2 ∧ p.1 ≠ p.2)).card = 3)) ∧
(∀ f c1 c2 : ZMod 3, c1 ≠ f → c2 ≠ f → c1 ≠ c2 → (c1 = f + 1 ↔ c2 = f + 2)) ∧
(∀ f1 f2 c1 c2 : ZMod 3, f1 ≠ f2 → c1 ≠ f1 → c2 ≠ f2 → c1 ≠ c2 →
  (-(f1 + f2) ≠ f1 ∧ -(f1 + f2) ≠ f2) ∧
  (c1 = -(f1 + f2) → c2 = f1) ∧ (c2 = -(f1 + f2) → c1 = f2)) ∧
(∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (forb c : Fin n → ZMod 3),
  (∀ u : Fin n, c u ≠ forb u) → (∀ u v : Fin n, adj u v = true → c v ≠ c u) →
  ∀ u v : Fin n, adj u v = true → forb u ≠ forb v → c u = -(forb u + forb v) → c v = forb u)) := by
  decide +kernel
