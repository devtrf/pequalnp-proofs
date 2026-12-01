import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3888
def rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 24, 25, 26, 28, 29, 30, 33, 34, 35, 37, 38, 39, 42, 46, 48, 50, 52, 54, 58, 62} : Finset Nat) ↔ (0 : Nat) = 1))

def bit (v : Bool) : ZMod 4 := if v then 1 else 0

def InHull (x : Fin 6 → Bool) : Prop :=
  ∃ c : (Fin 6 → Bool) → ZMod 4,
    (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * bit (p i)) = bit (x i)

noncomputable def modHull : Finset (Fin 6 → Bool) :=
  @Finset.filter _ InHull (fun x => Classical.propDecidable (InHull x)) Finset.univ

def code (p : Fin 6 → Bool) : ℕ :=
  ∑ i : Fin 6, if p i = true then 2^(i : Nat) else 0

def candidate (i : Fin 6) : Bool := (34 : ℕ).testBit i.val

def coefficients (p : Fin 6 → Bool) : ZMod 4 :=
  if code p = 0 then 3 else if code p = 2 ∨ code p = 32 then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma affineSum : (∑ p ∈ rel, coefficients p) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma affineCoordinates : ∀ i,
    (∑ p ∈ rel, coefficients p * bit (p i)) = bit (candidate i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma outside : candidate ∉ rel := by
  decide +kernel

lemma inside : candidate ∈ modHull := by
  classical
  unfold modHull
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, coefficients, affineSum, affineCoordinates⟩

end PEqualNP.Outside.L_lib_3888

open PEqualNP.Outside.L_lib_3888 in
theorem PEqualNP.Outside.L_lib_3888 : ¬ (
  let rel : Finset (Fin 6 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 24, 25, 26, 28, 29, 30, 33, 34, 35, 37, 38, 39, 42, 46, 48, 50, 52, 54, 58, 62} : Finset Nat) ↔ (0 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 6 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
    @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 4 rel = rel
) := by
  intro equal
  change modHull = rel at equal
  exact outside (equal ▸ inside)
