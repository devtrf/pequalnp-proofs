import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18533 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
let e3dot : ZMod 3 → ZMod 3 → ZMod 3 → ℤ := fun a b c =>
  u1 a * (u1 b * u1 c - 3 * u2 b * u2 c) - 3 * u2 a * (u1 b * u2 c + u2 b * u1 c);
(∀ cw ca cb : ZMod 3, ca ≠ cw → cb ≠ cw →
  (ca ≠ cb → e3dot cw ca cb = 8) ∧ (ca = cb → e3dot cw ca cb = -4)) ∧
(∀ (m : ℕ) (cw : ZMod 3) (pa pb : Fin m → ZMod 3),
  (∀ i : Fin m, pa i ≠ cw ∧ pb i ≠ cw) →
  let sSame : ℕ := (Finset.univ.filter (fun i : Fin m => pa i = pb i)).card;
  let sDiff : ℕ := (Finset.univ.filter (fun i : Fin m => pa i ≠ pb i)).card;
  let tot : ℤ := (Finset.univ : Finset (Fin m)).sum (fun i => e3dot cw (pa i) (pb i));
  tot = 8 * (sDiff : ℤ) - 4 * (sSame : ℤ) ∧
  (0 < tot ↔ sSame < 2 * sDiff) ∧
  (tot = 0 ↔ sSame = 2 * sDiff))) := by
  decide +kernel
