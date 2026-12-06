import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2381 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q : Nat, 4 ≤ q →
  let src : Fin 9 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 7, 0]
  let dst : Fin 9 → Fin 8 := ![1, 2, 3, 0, 5, 6, 7, 4, 4]
  let joined := fun (π : Fin 9 → Equiv.Perm (Fin (2*q)))
      (x y : Fin 8 × Fin (2*q)) => ∃ e,
    (x.1 = src e ∧ y.1 = dst e ∧ π e x.2 = y.2) ∨
    (y.1 = src e ∧ x.1 = dst e ∧ π e y.2 = x.2)
  let physical := fun (R : Fin q → Fin q → Prop) =>
    ∃ (π : Fin 9 → Equiv.Perm (Fin (2*q))) (f : Fin 8 → Fin (2*q) → Fin q),
      (∀ x y, Relation.ReflTransGen (joined π) x y) ∧
      (∀ e t, if e.val = 8 then R (f (src e) t) (f (dst e) (π e t))
        else f (src e) t = f (dst e) (π e t)) ∧
      ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = 2
  let probe := fun (lft rgt : Equiv.Perm (Fin q)) (i j : Fin q) =>
    ∃ t : Fin q, rgt t = j ∧ (lft t = i ∨
      ∃ u : Fin q, u.val = (t.val+1) % q ∧ lft u = i)
  let k := (q-1)*(q-3)
  ∃ (base : Fin q → Fin q → Prop) (cell : Fin k → Fin q × Fin q)
    (lft rgt : Fin k → Equiv.Perm (Fin q)),
    Function.Injective cell ∧ (∀ h, ¬ base (cell h).1 (cell h).2) ∧
    ∀ (bits : Fin k → Bool) (h : Fin k),
      physical (fun i j => probe (lft h) (rgt h) i j ∧
        (base i j ∨ ∃ t : Fin k, cell t = (i,j) ∧ bits t = true)) ↔ bits h = true) := by
  decide +kernel
