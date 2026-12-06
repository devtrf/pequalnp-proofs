import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25495 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ w : Nat, 0 < w → ∀ p q : Equiv.Perm (Fin w),
    let I := Bool × Fin w
    let J := Bool × Option (Fin w)
    let ord := fun s : Bool => if s then p else q
    let B := fun (j : J) (v : I) =>
      j.2.elim (if v.1 then some true else none) (fun i =>
        if !v.1 then some true else if v.2 = i then some false
        else if ord j.1 v.2 < ord j.1 i then some true else none)
    let fits := fun (j : J) (x : I → Bool) => ∀ v, B j v = none ∨ B j v = some (x v)
    let pins := fun j : J => ((Finset.univ : Finset I).filter (fun v => B j v ≠ none)).card
    let E := (Finset.univ : Finset (J × J)).filter (fun e =>
      e.1 ≠ e.2 ∧ ∃ x, fits e.1 x ∧ fits e.2 x)
    let sub := fun i j : J => ∀ x, fits i x → fits j x
    let K := E.filter (fun e => sub e.1 e.2 ∨ sub e.2 e.1)
    let pred := fun (o : Equiv.Perm (Fin w)) (i : Fin w) =>
      (Finset.univ : Finset (Fin w)).filter (fun j => o j < o i)
    let inv := ((Finset.univ : Finset (Fin w × Fin w)).filter (fun z =>
      p z.1 < p z.2 ∧ q z.2 < q z.1)).card
    let middle := (Finset.univ : Finset (Fin w)).filter (fun i =>
      ¬ (pred p i ⊆ pred q i) ∧ ¬ (pred q i ⊆ pred p i))
    let price := w*w+3*w+1+Nat.choose w 2 + 2*inv +
      ∑ i ∈ middle, (w+1+(pred p i ∩ pred q i).card)
    2*(∑ j, pins j) + E.card = 2*price + ∑ e ∈ K, min (pins e.1) (pins e.2)) := by
  decide +kernel
