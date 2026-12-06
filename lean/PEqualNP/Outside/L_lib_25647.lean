import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25647 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ (n m b w : Nat) (src dst : Fin m → Fin (n+1)) (z : Fin b → Fin m → Int),
let V := Fin (n+1)
let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
(∀ v : V, Relation.ReflTransGen adj 0 v) → m = n+b →
(∀ j v, (∑ e : Fin m, if dst e = v then z j e else 0) =
        (∑ e : Fin m, if src e = v then z j e else 0)) →
(∀ coeff : Fin b → ℚ, (∀ e, (∑ j : Fin b, coeff j * (z j e : ℚ)) = 0) →
  ∀ j, coeff j = 0) →
let weight := ∑ j : Fin b, ∑ e : Fin m, (z j e).natAbs
let inputs := 4*(n+1)+w+2
let enc := fun c : V → Fin 3 => List.ofFn (fun v => decide (c v = 1)) ++
                                 List.ofFn (fun v => decide (c v = 2))
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
  C.output < inputs+C.size ∧ C.size ≤ K*(n+1+m+weight+w) ∧
  ∀ (A B : V → Fin 3) (bits : Fin w → Bool),
    let h := ∑ j : Fin w, if bits j then 2^j.val else 0
    let word := enc A ++ enc B ++ List.ofFn bits ++ [false,true]
    ((C.wires word).getD C.output false = true ↔
      ∃ f : Fin (h+1) → V → Fin 3, f 0 = A ∧ f (Fin.last h) = B ∧
        (∀ i e, f i (src e) ≠ f i (dst e)) ∧
        (∀ i : Fin h, ∀ v, f i.castSucc v ≠ f i.succ v))) := by
  decide +kernel
