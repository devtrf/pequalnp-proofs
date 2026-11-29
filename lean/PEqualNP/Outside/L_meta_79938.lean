import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79938

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def circuit : Circuit :=
  ⟨[⟨.or, [10, 11]⟩,
  ⟨.or, [6, 12]⟩,
  ⟨.or, [8, 9]⟩,
  ⟨.or, [14, 10]⟩,
  ⟨.or, [7, 11]⟩,
  ⟨.or, [14, 16]⟩,
  ⟨.or, [9, 13]⟩,
  ⟨.or, [14, 13]⟩,
  ⟨.and, [1, 7]⟩,
  ⟨.and, [0, 15]⟩,
  ⟨.and, [3, 17]⟩,
  ⟨.and, [2, 13]⟩,
  ⟨.and, [4, 18]⟩,
  ⟨.and, [5, 19]⟩,
  ⟨.or, [20, 21]⟩,
  ⟨.or, [26, 22]⟩,
  ⟨.or, [27, 23]⟩,
  ⟨.or, [28, 24]⟩,
  ⟨.or, [29, 25]⟩], 30⟩

theorem circuitBasis : Monotone2 circuit := by
  simp [Monotone2, circuit]

theorem circuitReadsBack : ReadsBack 12 circuit := by
  unfold ReadsBack gateAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem circuitRows :
    PEqualNP.Represents.Represents
      (fun (i j : Fin 6) => Nat.testBit 66466812060 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_79938

theorem PEqualNP.Outside.L_meta_79938 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66466812060 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_79938.circuit, PEqualNP.Outside.L_meta_79938.circuitBasis, PEqualNP.Outside.L_meta_79938.circuitReadsBack, ?_,
    PEqualNP.Outside.L_meta_79938.circuitRows⟩
  decide +kernel
