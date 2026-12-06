import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1696 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p d : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let hits := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ edge ∈ G, edge.1 ∈ C ∨ edge.2 ∈ C
let bipOn := fun {n : Nat} (G : Finset (Fin n × Fin n)) (U S : Finset (Fin n)) =>
  ∀ edge ∈ G, edge.1 ∈ U → edge.2 ∈ U → (edge.1 ∈ S ↔ edge.2 ∉ S)
let pool := fun (fam : Finset (Finset (Fin p))) (bounded : Bool) =>
  ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (port : Fin p → Fin n) (w : Fin n → Nat),
    (∀ edge ∈ G, edge.1 < edge.2) ∧ Function.Injective port ∧ (∀ i, w (port i) = a i) ∧
    (bounded = true → n ≤ 5*d+4*p+2+(3*(p+(p*p)/4)+1)*2^d) ∧
    (∃ D S : Finset (Fin n), D.card ≤ d ∧ bipOn G (Finset.univ \ D) S) ∧
    (∀ b : Nat, (∃ C, hits G C ∧ C.sum w ≤ b) ↔ K ≤ b) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) → ∀ b : Nat,
        ((∃ C I, hits G C ∧ hits F I ∧ (∀ edge ∈ A, port edge.1 ∈ C ∨ edge.2 ∈ I) ∧
          C.sum w + I.card ≤ K+b) ↔
         ∃ Q ∈ fam, ∃ (L : Finset (Fin p)) (I : Finset (Fin t)), L ⊆ Q ∧ hits F I ∧
           (∀ edge ∈ A, edge.1 ∈ Q → edge.1 ∈ L ∨ edge.2 ∈ I) ∧ L.sum a + I.card ≤ b)
∀ fam : Finset (Finset (Fin p)), fam.Nonempty →
  (∀ X ∈ fam, ∀ Y ∈ fam, X ⊆ Y → X = Y) →
  let cuts := fun (B : Finset (Finset (Fin p))) (T : Finset (Fin p)) =>
    ∀ X ∈ B, ∃ i ∈ T, i ∈ X
  let criterion :=
    ∃ (S : Finset (Fin p)) (piece : Fin (2^d) → Finset (Finset (Fin p))),
      (∀ j, (piece j).Nonempty ∧ piece j ⊆ fam) ∧
      (∀ X ∈ fam, ∃ j, X ∈ piece j) ∧
      ∀ j (T : Finset (Fin p)), cuts fam T → (∀ i ∈ T, ¬ cuts fam (T.erase i)) →
        (∃ i ∈ T, cuts (piece j) {i}) ∨
        (∃ i ∈ T, ∃ k ∈ T, i ∈ S ∧ k ∉ S ∧ cuts (piece j) {i,k})
  (pool fam false ↔ criterion) ∧ (criterion → pool fam true)) := by
  decide +kernel
