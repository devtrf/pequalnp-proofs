import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25768 : (∃ (R C : ℕ) (X : List (List ℕ)) (G : ℕ) (K : List (List ℕ)) (F : List (List (List ℕ))) (W : List (List (List ℕ))) (T2 : ℕ) (S2 : List ℕ) (U : List ℕ) (U0 : List (List ℕ)) (V : List (List (List ℕ))) (CH CV : List (List ℕ)) (Kc : ℕ) (RW : List (List (List ℕ))) (OC : List ℕ) (B : List ℕ) (RP : List (List ℕ)),
  let D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0
  let cg : ℕ → ℕ := fun k => (K.getD k []).getD 0 0
  let ci : ℕ → ℕ := fun k => (K.getD k []).getD 1 0
  let cj : ℕ → ℕ := fun k => (K.getD k []).getD 2 0
  let cp : ℕ → ℕ := fun k => (K.getD k []).getD 3 0
  let f : ℕ → ℕ → ℕ → ℕ := fun g i j => ((F.getD g []).getD i []).getD j 0
  let hp : ℕ → ℕ → ℕ → ℕ := fun v t x => ((W.getD v []).getD t []).getD x 0
  let si : ℕ → ℕ → ℕ := fun v t => ci (hp v t 0) + hp v t 1 / 2
  let sj : ℕ → ℕ → ℕ := fun v t => cj (hp v t 0) + hp v t 1 % 2
  let ei : ℕ → ℕ → ℕ := fun v t => ci (hp v t 2) + hp v t 3 / 2
  let ej : ℕ → ℕ → ℕ := fun v t => cj (hp v t 2) + hp v t 3 % 2
  let up : ℕ → ℕ → ℕ := fun v t => if v.testBit (cg (hp v t 0)) = true then f (cg (hp v t 0)) (ei v t) (ej v t) else f (cg (hp v t 0)) (si v t) (sj v t)
  let dn : ℕ → ℕ → ℕ := fun v t => if v.testBit (cg (hp v t 0)) = true then f (cg (hp v t 0)) (si v t) (sj v t) else f (cg (hp v t 0)) (ei v t) (ej v t)
  let gap : ℕ → ℕ → ℕ := fun a b => (a - b) + (b - a)
  let al : ℕ → ℕ → ℕ → ℕ → Bool := fun T i j t => T.testBit (3 * (i * C + j) + t)
  let one : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun a i0 j0 t0 i j t => if i = i0 ∧ j = j0 then decide (t = t0) else a i j t
  let solok : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → Prop := fun a M A =>
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C →
       (D i j = 1 → M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∧
       (D i j = 2 → M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∧
       (D i j = 0 →
          (a i j 0 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∨
          (a i j 1 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∨
          (a i j 2 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = true) ∨
          (a i j 0 = true ∧ a i j 1 = true ∧ a i j 2 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = false))) ∧
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 2 < R → j + 2 < C →
       (M.testBit (i * C + j) != M.testBit ((i + 1) * C + (j + 1))) = (A.testBit (i * C + (j + 1)) != A.testBit ((i + 1) * C + j)))
  let l1ok : (ℕ → ℕ → ℕ → Bool) → ℕ → List ℕ → List (List ℕ) → Prop := fun a0 T S0 S =>
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
       (al T i j 0 = true ∨ al T i j 1 = true ∨ al T i j 2 = true) ∧
       (∀ t : ℕ, t < 3 → al T i j t = true →
          a0 i j t = true ∧
          solok (one (al T) i j t) ((S.getD (3 * (i * C + j) + t) []).getD 0 0) ((S.getD (3 * (i * C + j) + t) []).getD 1 0))) ∧
    solok (al T) (S0.getD 0 0) (S0.getD 1 0)
  let eh : ℕ → ℕ → ℕ := fun i j => (CH.getD i []).getD j 0
  let ev : ℕ → ℕ → ℕ := fun i j => (CV.getD i []).getD j 0
  let sg : ℕ → ℤ := fun c => if c % 2 = 0 then 1 else -1
  let co : ℕ → ℕ → ℕ → ℤ := fun i j k =>
    (if eh i j / 2 = k then sg (eh i j) else 0) + (if ev i (j + 1) / 2 = k then sg (ev i (j + 1)) else 0) -
    (if eh (i + 1) j / 2 = k then sg (eh (i + 1) j) else 0) - (if ev i j / 2 = k then sg (ev i j) else 0)
  let rw : ℕ → ℕ → ℕ → ℕ := fun i j x => ((RW.getD i []).getD j []).getD x 0
  let rn : ℕ → ℕ → ℕ := fun i j => (((RW.getD i []).getD j []).length - 1) / 2
  let rk : ℕ → ℕ → ℕ → ℕ := fun i j t => rw i j (2 * t + 1)
  let rc : ℕ → ℕ → ℕ → ℤ := fun i j t => (rw i j (2 * t + 2) : ℤ) - 4
  let sm : ℕ → ℕ → ℤ := fun i j => ((List.range (rn i j)).map (fun t => rc i j t)).sum
  let grp : ℕ → Prop := fun g => ∃ i : ℕ, i < R ∧ ∃ j : ℕ, j < C ∧ (i + 1 < R ∧ j + 1 < C ∧ (D i j = 1 ∨ D i j = 2) ∧ eh i j / 2 = g)
  let ptok : List ℕ → Prop := fun pt =>
    1 ≤ pt.getD 0 0 ∧ (∀ k : ℕ, k < Kc → pt.getD (k + 1) 0 ≤ 2 * pt.getD 0 0) ∧
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
       ((List.range (rn i j)).map (fun u => rc i j u * ((pt.getD (rk i j u + 1) 0 : ℤ) - (pt.getD 0 0 : ℤ)))).sum = 0)
  (2 ≤ R ∧ 2 ≤ C ∧ R * C ≤ 36) ∧
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → D i j ≤ 2) ∧
  (∀ k : ℕ, k < K.length →
     ci k + 1 < R ∧ cj k + 1 < C ∧
     (k < G → cg k = k) ∧
     (G ≤ k → cp k < k ∧ cg (cp k) = cg k ∧
        ((ci (cp k) = ci k ∧ (cj (cp k) = cj k + 1 ∨ cj (cp k) + 1 = cj k)) ∨
         (cj (cp k) = cj k ∧ (ci (cp k) = ci k + 1 ∨ ci (cp k) + 1 = ci k)))) ∧
     ((D (ci k) (cj k) = 1 ∧
        ((f (cg k) (ci k) (cj k + 1) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k) + 2) ∨
         (f (cg k) (ci k) (cj k) = f (cg k) (ci k) (cj k + 1) + 1 ∧ f (cg k) (ci k) (cj k) = f (cg k) (ci k + 1) (cj k) + 1 ∧ f (cg k) (ci k) (cj k) = f (cg k) (ci k + 1) (cj k + 1) + 2))) ∨
      (D (ci k) (cj k) = 2 ∧
        ((f (cg k) (ci k) (cj k + 1) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k) (cj k) = f (cg k) (ci k + 1) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k)) ∨
         (f (cg k) (ci k) (cj k) = f (cg k) (ci k) (cj k + 1) + 1 ∧ f (cg k) (ci k + 1) (cj k) = f (cg k) (ci k) (cj k) + 1 ∧ f (cg k) (ci k + 1) (cj k + 1) = f (cg k) (ci k) (cj k)))))) ∧
  (∀ v : ℕ, v < 2 ^ G →
     (∀ t : ℕ, t < (W.getD v []).length →
        hp v t 0 < K.length ∧ hp v t 2 < K.length ∧ cg (hp v t 0) = cg (hp v t 2) ∧ hp v t 1 < 4 ∧ hp v t 3 < 4) ∧
     ((List.range (W.getD v []).length).map (fun t => dn v t + gap (ei v t) (si v ((t + 1) % (W.getD v []).length)) + gap (ej v t) (sj v ((t + 1) % (W.getD v []).length)))).sum
       < ((List.range (W.getD v []).length).map (fun t => up v t)).sum) ∧
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
     (al T2 i j 0 = true ∨ al T2 i j 1 = true ∨ al T2 i j 2 = true) ∧
     (∀ t : ℕ, t < 3 → al T2 i j t = true →
        l1ok (one (al T2) i j t) (U.getD (3 * (i * C + j) + t) 0) (U0.getD (3 * (i * C + j) + t) []) (V.getD (3 * (i * C + j) + t) []))) ∧
  solok (al T2) (S2.getD 0 0) (S2.getD 1 0) ∧
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → (j + 1 < C → eh i j / 2 < Kc) ∧ (i + 1 < R → ev i j / 2 < Kc)) ∧
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C →
     (D i j = 1 → eh i j = ev i (j + 1) ∧ ev i (j + 1) = eh (i + 1) j ∧ eh (i + 1) j = ev i j) ∧
     (D i j = 2 → eh i j = eh (i + 1) j ∧ ev i j = ev i (j + 1) ∧ ev i j / 2 = eh i j / 2 ∧ ev i j % 2 ≠ eh i j % 2) ∧
     (D i j = 0 →
        1 ≤ rw i j 0 ∧
        (∀ t : ℕ, t < rn i j → rk i j t < Kc ∧ rk i j t ∈ OC ∧ rc i j t ≠ 0 ∧ (∀ u : ℕ, u < t → rk i j u ≠ rk i j t)) ∧
        (∀ k : ℕ, k < Kc → co i j k = (rw i j 0 : ℤ) * ((List.range (rn i j)).map (fun t => if rk i j t = k then rc i j t else 0)).sum) ∧
        (rn i j = 0 ∨ ∃ t : ℕ, t < rn i j ∧ (rc i j t = 1 ∨ rc i j t = -1)) ∧
        (sm i j).natAbs % 2 = 0 ∧
        (∀ b : ℕ, b < B.length →
           ((List.range (rn i j)).filter (fun t => ((rc i j t).natAbs % 2 == 1) && (B.getD b 0).testBit (rk i j t))).length % 2
             = (if (sm i j).natAbs % 4 = 2 then 1 else 0)))) ∧
  0 < B.length ∧
  (∀ x : ℕ, x < OC.length → ∀ y : ℕ, y < x → OC.getD x 0 ≠ OC.getD y 0 →
     ∃ b : ℕ, b < B.length ∧
       ((B.getD b 0).testBit (OC.getD x 0) != (B.getD b 0).testBit (OC.getD y 0)) ≠ ((B.getD 0 0).testBit (OC.getD x 0) != (B.getD 0 0).testBit (OC.getD y 0))) ∧
  (∀ k ∈ OC, ptok (RP.getD k []) ∧ (RP.getD k []).getD (k + 1) 0 = 2 * (RP.getD k []).getD 0 0)) := by
  decide +kernel
