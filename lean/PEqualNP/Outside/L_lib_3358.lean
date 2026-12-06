import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3358 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m k T : Nat, 5 ≤ k → k+6 ≤ 3*m →
  let C := Fin 3
  let V := C × Fin m
  let U := (Finset.univ : Finset V)
  let W := (Finset.univ : Finset (V → C))
  let cross := (U ×ˢ U).filter (fun e => e.1.1 < e.2.1)
  let build := fun (a b : Nat) =>
    ∃ S : Finset V, ∃ K : Finset (V × V),
      S.card = k ∧ (∀ i : C, ∃ v ∈ U, v ∉ S ∧ v.1 = i) ∧
      (∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1) ∧
      (cross.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card ≤ T + K.card ∧
      ∀ G : SimpleGraph V,
        let fits := fun f : V → C => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v
        let input := (W.filter (fun f => fits f ∧ ∀ u ∈ U, u ∉ S → f u = 0)).card
        let output := (W.filter (fun g => fits g ∧
          (∀ u ∈ U, u ∉ S → ∀ v ∈ U, v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
          (∀ e ∈ K, g e.1 ≠ g e.2))).card
        a*output = b*input
  let budget := 2*m*k+2*k+1 ≤ T+2*m+(k+2)^2/3
  ((∃ a > 0, ∃ b > 0, build a b) ↔ budget) ∧ (build 1 2 ↔ budget)) := by
  decide +kernel
