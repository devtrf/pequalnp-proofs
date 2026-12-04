import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18537 : ((∀ lam k g : ℤ, 0 < g →
  let D : ℤ := (lam + k) * (lam + k) + g * g;
  g * g ≤ D ∧
  (D = g * g ↔ lam + k = 0) ∧
  (D ≤ 2 * g * g ↔ (lam + k) * (lam + k) ≤ g * g) ∧
  (lam + k ≠ 0 → g * g * D < D * D) ∧
  (∀ m : ℤ, 0 ≤ m → m * g * g ≤ (lam + k) * (lam + k) →
    (m + 1) * g * g ≤ D ∧ (m + 1) * (m + 1) * g * g * g * g ≤ D * D)) ∧
(∀ (n : ℕ) (lam e : Fin n → ℤ) (k g : ℤ),
  0 < g → (∀ i : Fin n, 0 ≤ e i) →
  let E_in : ℤ := (Finset.univ.filter (fun i : Fin n => (lam i + k) * (lam i + k) ≤ g * g)).sum e;
  let E_out : ℤ := (Finset.univ.filter (fun i : Fin n => g * g < (lam i + k) * (lam i + k))).sum e;
  let W_in : ℤ := (Finset.univ.filter (fun i : Fin n => (lam i + k) * (lam i + k) ≤ g * g)).sum
    (fun i => e i * ((lam i + k) * (lam i + k) + g * g));
  let W_out : ℤ := (Finset.univ.filter (fun i : Fin n => g * g < (lam i + k) * (lam i + k))).sum
    (fun i => e i * ((lam i + k) * (lam i + k) + g * g));
  E_in + E_out = (Finset.univ : Finset (Fin n)).sum e ∧
  W_in ≤ 2 * g * g * E_in ∧
  2 * g * g * E_out ≤ W_out)) := by
  decide +kernel
