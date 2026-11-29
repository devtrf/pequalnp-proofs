import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58083_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

lemma witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

lemma witness_size : witness.size ≤ 13 := by decide

set_option maxRecDepth 10000 in
lemma witness_eval : ∀ i j : Fin 6,
    witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (4311733 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58083_aux

theorem PEqualNP.Outside.L_meta_58083 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311733 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58083_aux.witness,
    PEqualNP.Outside.L_meta_58083_aux.witness_fanInTwo,
    PEqualNP.Outside.L_meta_58083_aux.witness_size,
    PEqualNP.Outside.L_meta_58083_aux.witness_eval⟩
