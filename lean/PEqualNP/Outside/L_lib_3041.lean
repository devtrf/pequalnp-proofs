import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3041 : (∀ m q t : ℕ, 6 ≤ m → 1 ≤ t →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let covers := fun (X : Finset K) (p : K) => ∀ e ∈ X, ¬ Disjoint (ends e) (ends p)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  let H := (Finset.univ : Finset K)
    let policy := ∃ (ask : Fin q → Finset (Fin q) → Finset K)
        (menu : Finset (Fin q) → Fin t → V → Fin 3),
      (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
      ∀ X : Finset K, (∃ p : K, covers X p) → ∀ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)), e ∈ X) →
        ∃ p : K, covers X p ∧ ∃ j : Fin t, fits (menu A j) p
    let c := min m (max (2^t) (2*t+1))
    policy ↔ m.choose 2 ≤ q + c.choose 2 + 2*(m-c)) := by
  decide +kernel
