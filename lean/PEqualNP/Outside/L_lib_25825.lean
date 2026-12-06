import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25825 : (∀ (Cl T : List (List ℕ)),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  let leafs : ℕ := ((Finset.range T.length).filter (fun i => (T.getD i []).length = 2)).card
  let nx : (ℕ → Bool) → ℕ → ℕ := fun A i =>
    if A ((T.getD i []).getD 0 0) then (T.getD i []).getD 2 0 else (T.getD i []).getD 1 0
  let tree : Prop :=
    0 < T.length ∧
    (∀ i : ℕ, i < T.length → ((T.getD i []).length = 2 ∨ ((T.getD i []).length = 3 ∧ i < (T.getD i []).getD 1 0 ∧
       (T.getD i []).getD 1 0 < (T.getD i []).getD 2 0 ∧ (T.getD i []).getD 2 0 < T.length))) ∧
    (∀ i j : ℕ, i < j → j < T.length → (T.getD i []).length = 3 → (T.getD j []).length = 3 →
       ((T.getD i []).getD 1 0 ≠ (T.getD j []).getD 1 0 ∧ (T.getD i []).getD 1 0 ≠ (T.getD j []).getD 2 0 ∧
        (T.getD i []).getD 2 0 ≠ (T.getD j []).getD 1 0 ∧ (T.getD i []).getD 2 0 ≠ (T.getD j []).getD 2 0))
  let finds : Prop :=
    ∀ (A : ℕ → Bool) (i : ℕ), i < T.length → (T.getD i []).length = 2 →
      (∀ R : ℕ → Prop, R 0 → (∀ j : ℕ, R j → (T.getD j []).length = 3 → R (nx A j)) → R i) →
      ((T.getD i []).getD 0 0 < Cl.length ∧
       ∀ p : ℕ, p < (Cl.getD ((T.getD i []).getD 0 0) []).length →
         (A ((Cl.getD ((T.getD i []).getD 0 0) []).getD p 0 / 2) != ((Cl.getD ((T.getD i []).getD 0 0) []).getD p 0 % 2 == 1)) =
           ((T.getD i []).getD 1 0 == 1))
  (∀ c : ℕ, c < Cl.length → 0 < (Cl.getD c []).length) →
  tree → finds →
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ 2 * Cp.length ≤ leafs) := by
  decide +kernel
