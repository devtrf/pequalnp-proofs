import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24548 : (∀ (n : ℕ) (Adj : Fin n → Fin n → Prop) (c : Fin n → ZMod 3) (u v : Fin n),
  (∀ x y, Adj x y → Adj y x) →
  (∀ x, ¬ Adj x x) →
  Adj u v → c u = c v →
  (∀ x y, Adj x y → c x = c y → (x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
  let c' : Fin n → ZMod 3 := fun z => if z = v then c v + 1 else c z
  let t : Fin n → Fin n → ℤ := fun x y =>
    if c y = c x + 1 then 1 else if c y = c x - 1 then -1 else if x = u then 3 else -3
  let t' : Fin n → Fin n → ℤ := fun x y =>
    if c' y = c' x + 1 then 1 else if c' y = c' x - 1 then -1 else if y = v then -3 else 3
  let psi : Fin n → ℤ := fun z => if z = v then -2 else 0
  (∀ x y, Adj x y → t' x y = t x y + psi y - psi x) ∧
  (∀ x y, Adj x y →
    (c' x = c' y ↔ (x = v ∧ c y = c v + 1) ∨ (y = v ∧ c x = c v + 1)))) := by
  decide +kernel
