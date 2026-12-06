import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2160 : (∀ (n m k g : ℕ) (A : Fin n → Fin m → Bool),
  0 < n → 0 < m → 0 < k →
  let tr := fun i : Fin n => (Finset.univ.filter fun r => ∀ c, A r c = A i c).card
  let tc := fun j : Fin m => (Finset.univ.filter fun c => ∀ r, A r c = A r j).card
  let B := (n - Finset.univ.sup tr) + (m - Finset.univ.sup tc)
  g+k = B →
  ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ),
    C.size ≤ g → PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C →
    (∀ gate ∈ C.gates, (gate.op = .and ∨ gate.op = .or) ∧ gate.inputs.length ≤ 2) →
    (∀ h, tap h < n+m+C.size) →
    let code := fun (i : Fin n) (j : Fin m) (h : Fin k) =>
      (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap h) false
    (∃ f : (Fin k → Bool) → Bool, ∀ i j, f (code i j) = A i j) →
    (∀ i j (x : Fin k → Bool), (∀ h, x h = true → code i j h = true) →
      ∃ i' j', code i' j' = x) ∧
    ∃ f : (Fin k → Bool) → Bool, (∀ i j, f (code i j) = A i j) ∧
      ∀ (h : Fin k) (d : Bool),
        (∃ x : Fin k → Bool, f (Function.update x h false) = d ∧
          f (Function.update x h true) = !d) ↔
        ∃ i j i' j', code i j h = false ∧ code i' j' h = true ∧
          (∀ p, p ≠ h → code i j p = code i' j' p) ∧ A i j = d ∧ A i' j' = !d) := by
  decide +kernel
