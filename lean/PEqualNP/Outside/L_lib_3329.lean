import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3329 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d s h : Nat), 6*(s+1) ≤ d →
  let P := Fin (3*d+s)
  let V := P ⊕ Fin h
  ∀ G : SimpleGraph V,
    (∀ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card +
      (if ∃ i : P, v = Sum.inl i then 1 else 0) ≤ 4) →
    (∀ S : Finset P, S.card ≤ 2*d+s ↔ ∃ (c : V → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i ∈ S, c (Sum.inl i) ≠ a) →
    let supp := fun x : Fin h => Finset.univ.filter (fun i : P => G.Adj (Sum.inr x) (Sum.inl i))
    let priv := fun i : P => Finset.univ.filter (fun x : Fin h => supp x = {i})
    (Finset.univ.filter (fun i : P => priv i = ∅)).card ≤ 4*s ∧
    ∃ R : Finset P, R.card ≤ 14*s ∧
      (∀ i ∉ R, ∃ x ∈ priv i, ∃ y : Fin h, y ≠ x ∧ i ∈ supp y ∧ (supp y).card ≤ 3) ∧
      ∀ i ∉ R, ∀ j ∉ R, i ≠ j → ∀ x y : Fin h, priv i = {x} → priv j = {y} →
        G.Adj (Sum.inr x) (Sum.inr y) → ∃ z : Fin h, supp z = {i,j}) := by
  decide +kernel
