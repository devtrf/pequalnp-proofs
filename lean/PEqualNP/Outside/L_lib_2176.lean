import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2176 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k b : Nat,
  let V := Fin k → Bool
  let D := 4^k
  let R := min (2^b) (k+1)
  let mass := fun j : Nat => (k.choose j)*3^(k-j)
  let peak := (Finset.range (k+1)).sup mass
  let window := fun a : Nat => (Finset.range R).sum (fun j => mass (a+j))
  let H := (Finset.range (k+2-R)).sup window
  let legal := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k) C ∧
    PEqualNP.NotBracket.notCount C ≤ b ∧ u < 2*k+C.size ∧ v < 2*k+C.size
  let good := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) =>
    Finset.univ.sum (fun x : V => (Finset.univ.filter (fun y : V =>
      let z := decide (((Finset.univ.filter (fun i : Fin k => x i = true ∧ y i = true)).card % 2) = 1)
      let ws := C.wires (List.ofFn x ++ List.ofFn y)
      ws.getD u false = z ∧ ws.getD v false = !z)).card)
  (∀ C u v, legal C u v → 2*good C u v ≤ D+H) ∧
  (∃ C u v, legal C u v ∧ C.size ≤ 8*(k+1)^2 ∧ D+H ≤ 2*good C u v+2*peak) ∧
  ((∃ C u v, legal C u v ∧ good C u v = D) ↔ k+1 ≤ 2^b)) := by
  decide +kernel
