import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2984 : (∀ m q t : ℕ, 6 ≤ m → 1 ≤ t →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  ∀ H : Finset K,
    let F := (Finset.univ : Finset K)
    let policy := ∃ (ask : Fin q → Finset (Fin q) → Finset K)
        (menu : Finset (Fin q) → Fin t → V → Fin 3),
      (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
      ∀ p ∈ F, ∀ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)),
          ¬ Disjoint (ends e) (ends p)) →
        ∃ j : Fin t, fits (menu A j) p
    ∀ M ⊆ H,
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (ends e) (ends f)) →
      (∀ N ⊆ H, (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint (ends e) (ends f)) →
        N.card ≤ M.card) →
      (policy ↔ m ≤ max (2^t) (2*t+1) +
        min (H.biUnion ends).card (min (2*q) (q+M.card)))) := by
  decide +kernel
