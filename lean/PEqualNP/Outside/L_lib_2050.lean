import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2050 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a b w p q e z : Nat,
let L := Fin a
let R := Fin b
let Board := Finset (L × R)
let Site := Sum L R
let Mask := Finset Site
let Pin := Site → Option Bool
let Reply := Option (Mask × Mask)
let ans := fun (D : Board) (u : Pin) =>
  let fam := (Finset.univ : Finset Mask).filter (fun W =>
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W)
  if fam.Nonempty then some (
    (Finset.univ : Mask).filter (fun v => ∀ W ∈ fam, v ∈ W),
    (Finset.univ : Mask).filter (fun v => ∃ W ∈ fam, v ∈ W))
  else (none : Reply)
let width := fun u : Pin => ((Finset.univ : Mask).filter (fun v => (u v).isSome)).card
∀ H : Board,
let m := H.powerset.sup (fun s =>
  if (s.image Prod.fst).card = s.card ∧ (s.image Prod.snd).card = s.card then s.card else 0)
let J := Fin (p+q)
let T := J → Option Reply
let solve := ∃ (f : J → T → Pin) (g : T → Board), (∀ i t, width (f i t) ≤ w) ∧
  (∀ (i : J) (s t : T), (∀ j : J, j.val < p ∧ p ≤ i.val → s j = t j) → f i s = f i t) ∧
  ∀ D ⊆ H, ∀ t : T,
    ((Finset.univ : Finset J).filter (fun i => (t i).isNone)).card ≤ z →
    ((Finset.univ : Finset J).filter (fun i => (t i).isSome ∧ t i ≠ some (ans D (f i t)))).card ≤ e → g t = D
let I := Fin m
solve ↔ H = ∅ ∨ 0 < w ∧ ∃ r : I → Nat, Finset.univ.sum r = p ∧
  ∀ l v : I → Nat, (∀ i, l i + 2*v i ≤ r i) →
  Finset.univ.sum l ≤ z → Finset.univ.sum v ≤ e →
  let E := e-Finset.univ.sum v
  let Z := z-Finset.univ.sum l
  let gap := fun i => r i-l i-2*v i
  Finset.univ.sum (fun i : I => if gap i ≤ E then 2*E+Z+1-gap i else 0) ≤ q) := by
  decide +kernel
