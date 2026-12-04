import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_22388 : (∀ (p : Nat → Rat) (d : Rat) (a w : Nat),
  (∀ j, j+1 < w →
    let h := p (a+j+1) - p (a+j)
    ((-d) ≤ h ∧ h ≤ d)) →
  let total := ((List.range w).map (fun j => p (a+j))).sum
  let error := total - (w : Rat) * p a
  let bound := (w : Rat) * ((w : Rat)-1) * d
  ((-bound) ≤ 2*error ∧ 2*error ≤ bound)) := by
  decide +kernel
