import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_15313 : (∀ (n : ℕ) (c : Fin n → ZMod 3) (a b w1 w2 : Fin n) (sa1 sb1 sa2 sb2 sab : ZMod 3),
  (c a - c w1 ≠ sa1 → c b - c w1 ≠ sb1 → c b - c a ≠ sab → sab = sb1 - sa1 →
    c a + c b + c w1 = sa1 + sb1) ∧
  (c a - c w1 ≠ sa1 → c b - c w1 ≠ sb1 → c b - c a ≠ sab → sab = sb1 - sa1 →
    c a - c w2 ≠ sa2 → c b - c w2 ≠ sb2 → sab = sb2 - sa2 →
    c w2 - c w1 = (sa2 + sb2) - (sa1 + sb1)) ∧
  (c a - c w1 ≠ sa1 → c b - c w1 ≠ sb1 → c b - c a ≠ sab → sab = sb1 - sa1 →
    c a - c w2 ≠ sa2 → c b - c w2 ≠ sb2 → sab = sb2 - sa2 →
    c w2 - c w1 ≠ (sa2 + sb2) - (sa1 + sb1) → False)) := by
  decide +kernel
