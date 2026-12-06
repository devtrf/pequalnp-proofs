import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25646 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n m t : Nat) (src dst : Fin m → Fin n),
let T := Fin n × Fin (t+1)
let z := n*(t+1)
let parity := fun (F : Finset (Fin m)) (i : Fin n) =>
  ((F.filter (fun e => src e = i)).card + (F.filter (fun e => dst e = i)).card) % 2
∃ (V H : Nat) (l r : Fin H → Fin V) (shore : Finset (Fin V))
    (port : (Fin m ⊕ T) ↪ Fin H),
  V+n = 5*m+3*z ∧ H+2*n = 6*m+3*z ∧
  (∀ e, l e ∈ shore ∧ r e ∉ shore) ∧ Function.Injective (fun e => (l e,r e)) ∧
  (∀ v : Fin V, (Finset.univ.filter (fun e => l e = v ∨ r e = v)).card ≤ 3) ∧
  Function.Injective (fun j => l (port j)) ∧ Function.Injective (fun j => r (port j)) ∧
  (∀ (a : T) (e : Fin H), r e = r (port (Sum.inr a)) ↔ e = port (Sum.inr a)) ∧
  let marks := fun (Y : Finset (Fin H)) => Finset.univ.filter (fun a : T => port (Sum.inr a) ∈ Y)
  let old := fun (Y : Finset (Fin H)) => Finset.univ.filter (fun i : Fin m => port (Sum.inl i) ∈ Y)
  let legal := fun (Y : Finset (Fin H)) => ∀ v : Fin V,
    (∀ a : T, v ≠ r (port (Sum.inr a))) → (Y.filter (fun e => l e = v ∨ r e = v)).card % 2 = 0
  ∀ (F : Finset (Fin m)) (S w : Finset T),
    let holes := Finset.univ.filter (fun i : Fin n => ∃ j : Fin (t+1), (i,j) ∉ S)
    let wanted := fun (i : Fin n) => (w.filter (fun a => a.1 = i)).card % 2
    (Finset.univ.filter (fun Y : Finset (Fin H) =>
      legal Y ∧ old Y = F ∧ marks Y ∩ S = w ∩ S)).card =
      if ∀ i : Fin n, i ∉ holes → parity F i = wanted i
      then 2^(z - S.card - holes.card) else 0) := by
  decide +kernel
