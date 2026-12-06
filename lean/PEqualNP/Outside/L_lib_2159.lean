import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2159 : (∀ (n m k g : ℕ) (A : Fin n → Fin m → Bool),
  0 < n → 0 < m → 0 < k →
  let fits : Prop := ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ)
      (lookup : (Fin k → Bool) → Bool),
    C.size ≤ g ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + m) C ∧
    (∀ gate ∈ C.gates, (gate.op = .and ∨ gate.op = .or) ∧ gate.inputs.length ≤ 2) ∧
    (∀ h, tap h < n + m + C.size) ∧
    ∀ i j, lookup (fun h => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap h) false) = A i j
  (∀ i i' : Fin n, i ≠ i' → 2 ≤ (Finset.univ.filter fun j => A i j ≠ A i' j).card) →
  (∀ j j' : Fin m, j ≠ j' → 2 ≤ (Finset.univ.filter fun i => A i j ≠ A i j').card) →
  g + k + 2 = n + m →
  (fits ↔ ∃ (u : Fin n) (v : Fin m) (r : Fin g ↪ Fin n) (c : Fin g ↪ Fin m),
    (∀ a, r a ≠ u ∧ c a ≠ v) ∧
    (∀ a, A (r a) (c a) = A (r a) v ∧ A (r a) v = A u (c a)) ∧
    ∀ a b, A (r a) (c b) = A (r b) (c a))) := by
  decide +kernel
