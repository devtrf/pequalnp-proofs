import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2296 : (let valid := fun (w : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack w C
∀ (n b : Nat) (S : Set (Fin n → Bool)) (z : Fin n → Bool)
    (f g : (Fin n → Bool) → Bool) (u v : Bool),
  let raw := fun (x : Fin n → Bool) => List.ofFn x ++ [false,true]
  let ext := fun (x : Fin n → Bool) (tag : Bool) => List.ofFn x ++ [tag,false,true]
  let holds := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Nat) =>
    ∀ x ∈ S, (C.wires (raw x)).getD p false = f x ∧ (C.wires (raw x)).getD q false = g x
  let enlarged := fun (j : Nat) =>
    ∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q : Fin (n+3+D.size)),
      valid (n+3) D ∧ D.size ≤ j ∧
      (∀ x ∈ S, (D.wires (ext x false)).getD p.val false = f x ∧
        (D.wires (ext x false)).getD q.val false = g x) ∧
      (D.wires (ext z true)).getD p.val false = u ∧ (D.wires (ext z true)).getD q.val false = v
  z ∈ S → (∃ x ∈ S, f x ≠ f z) → (∃ y ∈ S, g y ≠ g z) →
    (enlarged b ↔
      ∃ (C D : PEqualNP.CircuitLowerBounds.Circuit) (p q : Fin (n+2+C.size))
          (H L : Finset Nat) (p' q' : Nat),
        valid (n+2) C ∧ holds C p.val q.val ∧
        C.size + H.card + L.card + (if L.Nonempty then 1 else 0) ≤ b ∧
        H ∪ L ⊆ Finset.range (n+2+C.size) ∧
        let redirect := fun (a a' : Nat) =>
          a' = a ∨ (a ∈ H ∧ a' = n+1) ∨ (a ∈ L ∧ a' = n)
        List.Forall₂ (fun (a a' : PEqualNP.CircuitLowerBounds.Gate) =>
          a.op = a'.op ∧ List.Forall₂ redirect a.inputs a'.inputs) C.gates D.gates ∧
        redirect p.val p' ∧ redirect q.val q' ∧
        (D.wires (raw z)).getD p' false = u ∧ (D.wires (raw z)).getD q' false = v)) := by
  decide +kernel
