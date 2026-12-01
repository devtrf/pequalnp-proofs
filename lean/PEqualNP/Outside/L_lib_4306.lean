import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4306

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 25, 27, 29, 31, 34, 42, 46, 50, 58, 62, 65, 69, 77, 81, 85, 93, 96, 98, 100, 102, 106, 110, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))

def bit (v : Bool) : ZMod 3 := if v then 1 else 0

def InHull (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod 3,
    (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * bit (p i)) = bit (x i)

noncomputable def modHull : Finset (Fin 7 → Bool) :=
  @Finset.filter _ InHull (fun x => Classical.propDecidable (InHull x)) Finset.univ

def point (n : ℕ) (i : Fin 7) : Bool := n.testBit i.val

def coefficients (p : Fin 7 → Bool) : ZMod 3 :=
  (if p=point 3 then 1 else 0) + (if p=point 4 then 1 else 0) + (if p=point 6 then 2 else 0)

lemma at3 : point 3 ∈ rel := by
  simp only [rel,Finset.mem_filter,Finset.mem_univ,true_and]
  decide +kernel

lemma at4 : point 4 ∈ rel := by
  simp only [rel,Finset.mem_filter,Finset.mem_univ,true_and]
  decide +kernel

lemma at6 : point 6 ∈ rel := by
  simp only [rel,Finset.mem_filter,Finset.mem_univ,true_and]
  decide +kernel

lemma outside : point 1 ∉ rel := by
  simp only [rel,Finset.mem_filter,Finset.mem_univ,true_and]
  decide +kernel

lemma total : (∑ p ∈ rel, coefficients p) = 1 := by
  simp only [coefficients,Finset.sum_add_distrib,Finset.sum_ite_eq',at3,at4,at6,ite_true]
  decide +kernel

lemma values : ∀ i, (∑ p ∈ rel, coefficients p * bit (p i)) = bit (point 1 i) := by
  have calcBit : ∀ i : Fin 7, bit (point 3 i) + bit (point 4 i) + 2 * bit (point 6 i) = bit (point 1 i) := by
    decide +kernel
  intro i
  simpa only [coefficients,add_mul,ite_mul,zero_mul,one_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',at3,at4,at6,ite_true] using calcBit i

lemma inside : point 1 ∈ modHull := by
  classical
  unfold modHull
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, coefficients, total, values⟩

end PEqualNP.Outside.L_lib_4306

open PEqualNP.Outside.L_lib_4306 in
theorem PEqualNP.Outside.L_lib_4306 :
  ¬ (
  let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 25, 27, 29, 31, 34, 42, 46, 50, 58, 62, 65, 69, 77, 81, 85, 93, 96, 98, 100, 102, 106, 110, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 3 rel = rel) := by
  intro equal
  change modHull = rel at equal
  exact outside (equal ▸ inside)
