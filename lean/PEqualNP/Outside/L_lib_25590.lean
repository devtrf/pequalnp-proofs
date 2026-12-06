import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25590 : (∀ k : ℕ, 1 ≤ k →
  let A : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop := fun u v =>
    (u.val + 1) % (2 * k + 1) = v.val ∨ (v.val + 1) % (2 * k + 1) = u.val
  ∀ S : Finset (Fin (2 * k + 1)),
    (k < S.card → ∃ u ∈ S, ∃ v ∈ S, A u v) ∧
    (S.card = k → (∀ u ∈ S, ∀ v ∈ S, ¬ A u v) → ∀ w, w ∉ S → ∃ u ∈ S, A w u)) := by
  decide +kernel
