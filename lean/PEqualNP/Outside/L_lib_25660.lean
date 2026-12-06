import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25660 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)), G.Connected →
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
  let degree := fun u : Fin n => (Finset.univ.filter (fun v => G.Adj u v)).card
  let L := Finset.univ.filter (fun u => degree u = 1)
  ∀ (w : Fin n × Fin n → Nat), (∀ e ∈ E, 0 < w e) →
    let W := ∑ e ∈ E, w e
    let legal := fun (q : Nat) (h : Fin n → Nat) (x : Fin n → Fin n → Nat) =>
      (∀ u v, G.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u) ∧
      (∀ u v z, G.Adj u v → G.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
      ∀ i ∈ L, ∀ j, G.Adj i j → x i j = h i
    let fee := fun (x : Fin n → Fin n → Nat) => ∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)
    let internal := fun (U : Finset (Fin n)) => E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
    let shape := fun (U : Finset (Fin n)) (F : Finset (Fin n × Fin n)) =>
      F ⊆ internal U ∧ F.card + 1 = U.card ∧
      ∀ (A : Finset (Fin n)), A ⊆ U → A.Nonempty → A ≠ U →
        ∃ e ∈ F, (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A)
    let toll := fun (U : Finset (Fin n)) (F : Finset (Fin n × Fin n)) =>
      ∑ e ∈ E, if e ∈ F then 0 else
        w e * ((if e.1 ∈ U then 1 else 0) + (if e.2 ∈ U then 1 else 0))
    ∀ (C H : Finset (Fin n)), H ⊆ C → C ⊆ L →
      let h := fun i => if i ∈ H then 2 else if i ∈ C then 1 else 0
      let forest := fun (U : Fin n → Finset (Fin n)) (F : Fin n → Finset (Fin n × Fin n)) =>
        (∀ i ∈ H, i ∈ U i ∧ Disjoint (U i) (C.erase i) ∧ shape (U i) (F i)) ∧
        (∀ i ∈ H, ∀ j ∈ H, i ≠ j → Disjoint (U i) (U j))
      let K := sInf {c : Nat | ∃ U F, forest U F ∧ c = ∑ i ∈ H, toll (U i) (F i)}
      (∃ x, legal 2 h x ∧ fee x = 2*W+K) ∧
      ∀ x, legal 2 h x → 2*W+K ≤ fee x ∧
        (fee x = 2*W+K → ∃ U F, forest U F ∧ (∑ i ∈ H, toll (U i) (F i)) = K ∧
          ∀ e ∈ E, x e.1 e.2 + x e.2 e.1 = 2 +
            (H.filter (fun i => e.1 ∈ U i ∧ e ∉ F i)).card +
            (H.filter (fun i => e.2 ∈ U i ∧ e ∉ F i)).card)) := by
  decide +kernel
