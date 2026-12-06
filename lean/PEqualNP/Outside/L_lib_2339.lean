import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2339 : (∀ (k : Nat) (E : Finset (Fin k × Fin k)), (∀ e ∈ E, e.1 < e.2) →
  let b := 4*k+2
  let bits := fun (s : Finset (Fin k)) => List.ofFn (fun i : Fin k => decide (i ∈ s))
  let z := fun a a' d d' => bits a ++ bits a' ++ bits d ++ bits d' ++ [false,true]
  let indep := fun (s : Finset (Fin k)) => ∀ e ∈ E, ¬(e.1 ∈ s ∧ e.2 ∈ s)
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
    C.output < b+C.size ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 6*k+2*E.card+2 ∧
    ∃ anchor data : Fin k → Fin (b+C.size),
      let report := fun (tap : Fin k → Fin (b+C.size)) (x : List Bool) =>
        Finset.univ.filter (fun i => (C.wires x).getD (tap i).val false = true)
      (∀ a a' d d' : Finset (Fin k),
        let A := a ∩ a'
        let D := d ∩ d'
        let x := z a a' d d'
        (C.eval x = true ↔ A.Nonempty ∨ D.Nonempty) ∧
        report anchor x = A ∧
        ∀ i, i ∈ report data x ↔ i ∈ D ∧ (¬A.Nonempty ∨ indep D)) ∧
      ∀ w : Nat, (∀ a a' d d' : Finset (Fin k),
        let x := z a a' d d'
        (report anchor x).card + (report data x).card ≤ w) ↔
        ∀ s : Finset (Fin k), indep s → k+s.card ≤ w) := by
  decide +kernel
