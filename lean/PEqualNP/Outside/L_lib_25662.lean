import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25662 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
    let price := fun q h => sInf {P : Nat | ∃ x, legal q h x ∧ fee x = P}
    let bin := fun (S : Finset (Fin n)) => price 1 (fun i => if i ∈ S then 1 else 0)
    let base := price 2 (fun _ => 0)
    let probe := fun (i : Fin n) (S : Finset (Fin n)) =>
      price 2 (fun j => if j = i then 2 else if j ∈ S then 1 else 0) - base
    let bonus := fun (i j : Fin n) => bin {i,j} + bin ∅ - (bin {i} + bin {j})
    ∀ (q : Nat) (h : Fin n → Nat), (∀ i ∈ L, h i ≤ q) →
      let pos := fun t : Nat => L.filter (fun i => t < h i)
      let high := fun t : Nat => L.filter (fun i => q-t ≤ h i)
      let mid := pos (q/2)
      let binary := bin ∅ + ∑ i ∈ mid,
        ((bin {i} - bin ∅) + (mid.filter (fun j => j < i)).sup (fun j => bonus i j))
      let layers := ∑ t ∈ Finset.range (q/2), ∑ i ∈ high t, probe i ((pos t).erase i)
      base = 2*W ∧ price q h = (q/2)*base + layers + (q % 2)*binary) := by
  decide +kernel
