import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2181 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ b l k : Nat, 0 < b → 2 ≤ l →
  let p := b+l
  let mesh := fun (x y : Int) => x % (p : Int) ≤ b ∨ y % (p : Int) ≤ b
  let C := Int → Int → Fin 3
  let proper := fun (T : Int → Int → Prop) (f : C) => ∀ x y, T x y →
    (T (x+1) y → f x y ≠ f (x+1) y) ∧ (T x (y+1) → f x y ≠ f x (y+1))
  let ink := fun (t : Int) => Fin.ofNat 3 (t % 3).toNat
  ∀ (h : Fin k → Nat) (ox oy : Fin k → Int) (rx ry : Fin k → Bool),
  let a := fun i => h i*p + b/2
  let e := b % 2
  let d := fun i => 2*a i+e
  let radius := fun i => a i+6
  let atAxis := fun (m : Int) (rev : Bool) (t : Int) =>
    m*(p : Int) + (if rev then (b : Int)-t else t)
  let loc := fun (i : Fin k) (u v : Int) => (atAxis (ox i) (rx i) u, atAxis (oy i) (ry i) v)
  let coord := fun (m : Int) (rev : Bool) (x : Int) =>
    if rev then (b : Int) + m*(p : Int)-x else x-m*(p : Int)
  let square := fun (i : Fin k) (lo hi x y : Int) =>
    lo ≤ coord (ox i) (rx i) x ∧ coord (ox i) (rx i) x ≤ hi ∧
    lo ≤ coord (oy i) (ry i) y ∧ coord (oy i) (ry i) y ≤ hi
  let collar := fun i => square i (-(radius i : Int)) ((d i : Int) + radius i)
  (∀ i j, i ≠ j → ∀ x y, collar i x y → ¬collar j x y) →
  ∀ bank : Fin k → C,
    (∀ i, proper (fun u v => 0 ≤ u ∧ u ≤ a i ∧ 0 ≤ v ∧ v ≤ a i ∧ mesh u v) (bank i)) →
    ∃ (f : C) (H : Int → Int → Int), proper mesh f ∧
      (∀ x y, |H (x+1) y-H x y| = 1 ∧ |H x (y+1)-H x y| = 1) ∧
      (∀ x y, mesh x y → (∀ i, ¬square i 1 ((d i : Int)-1) x y) → f x y = ink (H x y)) ∧
      (∀ x y, mesh x y → (∀ i, ¬collar i x y) → f x y = ink ((x+y) % 2)) ∧
      ∀ i (u v : Int), 0 ≤ u → u ≤ d i → 0 ≤ v → v ≤ d i → mesh u v →
        let fold := fun (t : Int) => min t ((d i : Int)-t)
        let rot := fun (t : Int) => if (a i : Int) < t then e else 0
        f (loc i u v).1 (loc i u v).2 =
          bank i (fold u) (fold v) + Fin.ofNat 3 (rot u + rot v)) := by
  decide +kernel
