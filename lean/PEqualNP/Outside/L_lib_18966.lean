import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18966 : (∀ (n m : ℕ) (adj : Fin n → Fin n → Prop)
  (I : Fin m → Finset (Fin n)) (w : Fin m → ℝ) (a : Fin n → ℝ) (B : ℝ),
  (∀ j : Fin m, ∀ u ∈ I j, ∀ v ∈ I j, ¬adj u v) →
  (∀ j : Fin m, 0 ≤ w j) →
  (Finset.univ : Finset (Fin m)).sum w = 3 →
  (∀ v : Fin n, ((Finset.univ : Finset (Fin m)).filter (fun j => v ∈ I j)).sum w = 1) →
  (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, ¬adj u v) → S.sum a ≤ B) →
  (Finset.univ : Finset (Fin n)).sum (fun v => a v * ((1 : ℝ) / 3)) ≤ B) := by
  decide +kernel
