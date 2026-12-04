import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono

theorem PEqualNP.Outside.L_lib_14283 : (∀ (N m W r m_p S a b T Δ : ℕ) (f : (Fin N → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  m + W ≤ N →
  r ≤ N →
  m_p ≤ m →
  m_p ≤ r →
  0 < b →
  a ≤ b →
  (∀ x y : Fin N → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true) →
  PEqualNP.MetaComplexity.Monotone2 C →
  C.size ≤ S →
  (∀ x : Fin N → Bool,
    ((Finset.univ.filter (fun i : Fin N => x i = true)).card < m_p → C.eval (List.ofFn x) = false) ∧
    ((Finset.univ.filter (fun i : Fin N => x i = true)).card = m_p → C.eval (List.ofFn x) = f x) ∧
    (m_p < (Finset.univ.filter (fun i : Fin N => x i = true)).card → C.eval (List.ofFn x) = true)) →
  b * (∑ j ∈ Finset.Ioc m_p r, Nat.choose (m + W) j * Nat.choose (N - (m + W)) (r - j)) + Δ ≤
    b * (∑ j ∈ Finset.Ioc m_p r, Nat.choose m j * Nat.choose (N - m) (r - j)) + a * (Nat.choose m m_p * Nat.choose (N - m) (r - m_p)) →
  8 * (N + 2) * (b * Nat.choose N r) ^ 2 ≤ T * Δ ^ 2 →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ T * S + 2 * T ^ 2 + 2 ∧
    (∀ y : Fin N → Bool,
      m ≤ (Finset.univ.filter (fun i : Fin N => y i = true)).card →
      (Finset.univ.filter (fun i : Fin N => y i = true)).card ≤ m + W →
      f y = false →
      M.eval (List.ofFn y) = false) ∧
    (∀ x : Fin N → Bool,
      m ≤ (Finset.univ.filter (fun i : Fin N => x i = true)).card →
      (Finset.univ.filter (fun i : Fin N => x i = true)).card ≤ m + W →
      f x = true →
      a * (Finset.univ.filter (fun R : Finset (Fin N) => R.card = r ∧ (Finset.univ.filter (fun i : Fin N => x i = true ∧ i ∈ R)).card = m_p)).card ≤
        b * (Finset.univ.filter (fun R : Finset (Fin N) => R.card = r ∧ (Finset.univ.filter (fun i : Fin N => x i = true ∧ i ∈ R)).card = m_p ∧ f (fun i => x i && decide (i ∈ R)) = true)).card →
      M.eval (List.ofFn x) = true)) := by
  decide +kernel
