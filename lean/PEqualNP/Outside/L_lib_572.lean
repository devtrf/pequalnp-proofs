import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_572 : (∀ (n : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C →
  let W := Fin n → Bool
  let f := fun (x : W) => C.eval (List.ofFn x)
  let essential := (Finset.univ : Finset (Fin n)).filter (fun j =>
    ∃ x : W, f (Function.update x j false) ≠ f (Function.update x j true))
  ∀ (a b c : Fin n) (x : W) (t : Bool), a ≠ b → a ≠ c → b ≠ c →
    let atBits := fun (u v w : Bool) =>
      f (Function.update (Function.update (Function.update x a u) b v) c w)
    atBits true false false = t → atBits false true true = t →
    atBits false true false = !t → atBits false false true = !t →
    atBits true true false = !t →
    (∃ y : W, f (Function.update y c false) = t ∧ f (Function.update y c true) = !t) →
    let inv := (C.gates.filter (fun g =>
      @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.not) (Classical.propDecidable _))).length
    1 ≤ inv ∧ essential.card + 1 ≤ C.size - inv) := by
  decide +kernel
