import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26129 : (∃ (Cl : List (List ℕ)) (n : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
    S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
  let z0 : List (List ℕ) → Prop := fun F =>
    ∃ X : Finset ℕ, X ⊆ Finset.range F.length ∧ (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c ∈ X → naeL F A c) ∧
      ∀ Y : Finset ℕ, Y ⊆ X → Y.card ≤ (varsL F Y).card
  let mg : ℕ → ℕ → ℕ → List (List ℕ) → List (List ℕ) := fun u v s F =>
    F.map (fun C => C.map (fun l => if l / 2 = v then 2 * u + (l % 2 + s) % 2 else l))
  let gt : ℕ → List (List ℕ) → Prop := fun T =>
    Nat.rec (motive := fun _ => List (List ℕ) → Prop) (fun F => z0 F)
      (fun _ ih F => z0 F ∨ ∃ u v : ℕ, u ≠ v ∧ ih (mg u v 0 F) ∧ ih (mg u v 1 F)) T
  n ≤ 9 ∧
  (∀ c : ℕ, c < Cl.length → (2 ≤ (Cl.getD c []).length ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) ∧
  bad Cl ∧ minl Cl ∧ Cl.length = n + 1 ∧
  ¬ gt 2 Cl) := by
  decide +kernel
