import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3323 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n q m N k : Nat), 2 ≤ q → 2 ≤ k → k ≤ m → m ≤ N →
∀ (z : Fin n → Fin q) (d : Fin q),
  let a := fun i : Fin q => (Finset.univ.filter (fun v : Fin n => z v = i)).card
  ((a d = N ∧ ∀ i, i ≠ d → a i = m) ∨
   (a d = m ∧ (∀ i, i ≠ d → a i = N) ∧ N ≤ m*(N/k))) →
  let price := k * (Finset.univ : Finset (Fin q × Fin q)).sum (fun ij =>
    if ij.1 < ij.2 then max (a ij.1) (a ij.2) else 0)
  let V := Fin n
  let C := Fin q
  let cost := fun (G : SimpleGraph V) (w : V → C) =>
    ((Finset.univ : Finset (V × V)).filter (fun uv =>
      uv.1 < uv.2 ∧ G.Adj uv.1 uv.2 ∧ w uv.1 = w uv.2)).card
  let planted := fun (w : V → C) => ∃ g : Equiv.Perm C, ∀ v, w v = g (z v)
  let stable := fun (G : SimpleGraph V) =>
    (∀ u v, G.Adj u v → z u ≠ z v) ∧ (∀ w, ¬ planted w → k ≤ cost G w)
  (∀ H : SimpleGraph V, stable H → price ≤ H.edgeFinset.card) ∧
  ∃ G : SimpleGraph V, stable G ∧ G.edgeFinset.card = price ∧
    (∃ w, ¬ planted w ∧ cost G w = k) ∧
    (3 ≤ k → ∀ w, cost G w = k → ∃ (g : Equiv.Perm C) (v : V),
      w v ≠ g (z v) ∧ ∀ u : V, u ≠ v → w u = g (z u))) := by
  decide +kernel
