import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18541 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj v w = adj w v) →
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
  ∀ u v : Fin n, adj u v = true →
    let Sc1 : ℤ := (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum (fun w => u1 (c w));
    let Sc2 : ℤ := (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum (fun w => u2 (c w));
    let Qc1 : ℤ := (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum
      (fun w => u1 (c w) * u1 (c w) - 3 * u2 (c w) * u2 (c w));
    let Qc2 : ℤ := (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum
      (fun w => 2 * u1 (c w) * u2 (c w));
    let C1 : ℤ := Sc1 * Sc1 - 3 * Sc2 * Sc2 - Qc1;
    let C2 : ℤ := 2 * Sc1 * Sc2 - Qc2;
    C1 = 2 * ((k : ℤ) - 1) * ((k : ℤ) * u1 (c u) - 2 * u1 (c v)) ∧
    C2 = -(2 * ((k : ℤ) - 1)) * ((k : ℤ) * u2 (c u) - 2 * u2 (c v)) ∧
    u1 (c u) * C1 - 3 * u2 (c u) * C2 = 8 * ((k : ℤ) - 1) * ((k : ℤ) + 1)) := by
  decide +kernel
