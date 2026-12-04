import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18542 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
(∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
  ∀ w : Fin n,
    (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
      adj w t.1 = true ∧ adj w t.2.1 = true ∧ adj w t.2.2 = true ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).sum
      (fun t => u1 (c t.1) * u1 (c t.2.1) * u1 (c t.2.2) -
        3 * (u1 (c t.1) * u2 (c t.2.1) * u2 (c t.2.2) +
             u2 (c t.1) * u1 (c t.2.1) * u2 (c t.2.2) +
             u2 (c t.1) * u2 (c t.2.1) * u1 (c t.2.2))) =
      -8 * (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) + 4) ∧
    (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
      adj w t.1 = true ∧ adj w t.2.1 = true ∧ adj w t.2.2 = true ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).sum
      (fun t => u1 (c t.1) * u1 (c t.2.1) * u2 (c t.2.2) +
        u1 (c t.1) * u2 (c t.2.1) * u1 (c t.2.2) +
        u2 (c t.1) * u1 (c t.2.1) * u1 (c t.2.2) -
        3 * u2 (c t.1) * u2 (c t.2.1) * u2 (c t.2.2)) = 0) ∧
(∀ k : ℤ, 6 * k * k * (k - 1) * (k - 1) - 4 * k * k * (k - 1) * (k - 2) -
  2 * k * (k - 1) * (k - 2) * (k - 3) = 12 * k * (k - 1) * (k - 1))) := by
  decide +kernel
