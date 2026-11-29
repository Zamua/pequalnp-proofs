import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65850
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [11, 2]⟩,
    ⟨.or, [1, 2]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [12, 5]⟩, ⟨.and, [13, 6]⟩,
    ⟨.and, [15, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 19]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 20]⟩], 24⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem earlier : NestedCover.ReadsBack 10 witness := by
  have h : ∀ j : Fin witness.gates.length,
      ((NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 10+j.val))) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j,hj⟩) i hi)

end PEqualNP.Outside.L_meta_65850

theorem PEqualNP.Outside.L_meta_65850 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20420771 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65850.witness, PEqualNP.Outside.L_meta_65850.mono,
    PEqualNP.Outside.L_meta_65850.earlier, by decide, ?_⟩
  unfold PEqualNP.Represents.Represents
  decide +kernel
