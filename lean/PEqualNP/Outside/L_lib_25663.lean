import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25663 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (T : SimpleGraph (Fin n)) (_tree : T.IsTree),
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2)
  let degree := fun u : Fin n => (Finset.univ.filter (fun v => T.Adj u v)).card
  let L := Finset.univ.filter (fun u => degree u = 1)
  let crosses := fun (U : Finset (Fin n)) (e : Fin n × Fin n) =>
    (e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U)
  let iso := fun (weights : Fin n × Fin n → Nat) (v : Fin n) (S : Finset (Fin n)) =>
    sInf {B : Nat | ∃ U : Finset (Fin n), v ∈ U ∧ Disjoint U S ∧
      B = ∑ e ∈ E, if crosses U e then weights e else 0}
  ∀ (w : Fin n × Fin n → Nat) (edge : Fin n × Fin n), edge ∈ E →
    edge.1 ∉ L → edge.2 ∉ L → ∀ (k : Nat), 2 ≤ k →
    let rate := fun (c : Nat) (f : Fin n × Fin n) => if f = edge then c else w f
    let A := L.filter (fun i => T.dist i edge.1 < T.dist i edge.2)
    let B := L.filter (fun i => T.dist i edge.2 < T.dist i edge.1)
    let reach := fun (root : Fin n) (side : Finset (Fin n)) =>
      side.sup (fun i => iso (rate 0) root {i})
    let fan := fun (root : Fin n) (side : Finset (Fin n)) =>
      (side.powerset.filter (fun S => S.card < k)).sup (fun S => iso (rate 0) root S)
    let cap := max (min (reach edge.1 A) (fan edge.2 B)) (min (reach edge.2 B) (fan edge.1 A))
    (∀ (c : Nat), ∀ i ∈ L, ∀ S : Finset (Fin n), S ⊆ L.erase i → S.card < k →
      iso (rate c) i S = iso (rate (min c cap)) i S) ∧
    ∃ i ∈ L, ∃ S : Finset (Fin n), S.card < k ∧ ((i ∈ A ∧ S ⊆ B) ∨ (i ∈ B ∧ S ⊆ A)) ∧
      ∀ c : Nat, iso (rate c) i S = min c cap) := by
  decide +kernel
