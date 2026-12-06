import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2978 : (∀ m : ℕ, 6 ≤ m →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  ∀ F : Finset K,
    (∃ ban : V → Fin 3, ∀ p ∈ F, fits ban p) ↔
    (∃ bit : V → Bool, ∀ p ∈ F, bit p.val.1 ≠ bit p.val.2) ∨
    (∃ D : Finset V, D.card ≤ 2 ∧ ∀ p ∈ F, ¬ Disjoint D (ends p))) := by
  decide +kernel
