import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1897 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (r b : Nat),
let V := Sum Bool (Fin r)
let Mask := Finset V
let Probe := Mask × Mask
let u : V := Sum.inl false
let v : V := Sum.inl true
let pair : V → V → Mask → Nat := fun a c X => if (a ∈ X ↔ c ∈ X) then 2 else 1
let mass : Bool → Mask → Nat := fun on X =>
  (if on = true then pair u v X else 1) * (Finset.univ : Finset (Fin r)).prod
    (fun i => pair u (Sum.inr i) X * pair v (Sum.inr i) X)
let wt : Bool → Probe → Mask → Nat := fun on q X =>
  if q.1 ⊆ X ∧ Disjoint q.2 X then mass on X else 0
let P : Bool → Probe → Mask → ℚ := fun on q X =>
  (wt on q X : ℚ) / ((Finset.univ.sum (wt on q) : Nat) : ℚ)
let legal := fun q : Probe => Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card ≤ b
let k := min r (b-1)
let x := fun j : Nat => ((5 : ℚ)/4)^(r-j) / 2^j
let scale := max 1 (x k)
∀ n : Nat,
let Trace := Fin n → Mask
let Policy := Fin n → Trace → Probe
let causal := fun f : Policy => ∀ (i : Fin n) (s t : Trace),
  (∀ j : Fin n, j < i → s j = t j) → f i s = f i t
let law : Bool → Policy → Trace → ℚ := fun on f s =>
  (Finset.univ : Finset (Fin n)).prod (fun i => P on (f i s) (s i))
(∀ f : Policy, causal f → (∀ i s, legal (f i s)) →
  let tv := ((Finset.univ : Finset Trace).sum (fun s => abs (law false f s - law true f s))) / 2
  2 * scale * tv ≤ (n : ℚ)) ∧
(648 * scale ≤ (n : ℚ) → ∃ q : Probe, legal q ∧ ∃ c : Nat,
  let saysAbsent := fun s : Trace =>
    c ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => ¬(u ∈ s i ↔ v ∈ s i))).card
  3/4 ≤ ((Finset.univ : Finset Trace).filter saysAbsent).sum (law false (fun _ _ => q)) ∧
  3/4 ≤ ((Finset.univ : Finset Trace).filter (fun s => ¬saysAbsent s)).sum
    (law true (fun _ _ => q)))) := by
  decide +kernel
