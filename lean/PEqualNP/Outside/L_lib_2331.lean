import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2331 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k l b : Nat,
  let V := Finset (Fin k)
  let odd := fun x y : V => (x ∩ y).card % 2 = 1
  let fit := fun (h : V → Finset (Fin l)) (S : Finset V) =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat),
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k+l) C ∧
      PEqualNP.NotBracket.notCount C ≤ b ∧ u < 3*k+l+C.size ∧ v < 3*k+l+C.size ∧
      ∀ x ∈ S, ∀ y : V,
        let w := C.wires ((List.ofFn fun i : Fin k => decide (i ∈ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∉ x)) ++
          (List.ofFn fun i : Fin k => decide (i ∈ y)) ++
          (List.ofFn fun j : Fin l => decide (j ∈ h y)))
        w.getD u false = decide (odd x y) ∧ w.getD v false = !(decide (odd x y))
  let B := 2^b
  let q := 2^l
  let d := B*q-1
  let shat := fun (S : Finset V) (T : V) =>
    ∀ a : V, a ⊆ T → ∃ x ∈ S, x ∩ T = a
  ∀ h : V → Finset (Fin l),
    (∀ (S : Finset V) (T : V), fit h S → shat S T → T.card + 1 ≤ B*q) ∧
    (0 < l →
    (∀ (S A : Finset V) (T R : V), fit h S → fit h A → shat S T → shat A R →
      T.card = d → R.card = d → T = R) ∧
    (∀ S : Finset V, fit h S →
      S.card ≤ 1 + (Finset.range d).sum (fun i => Nat.choose k i)))) := by
  decide +kernel
