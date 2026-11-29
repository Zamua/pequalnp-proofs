import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79988
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [14, 10]⟩,
    ⟨.or, [7, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [7, 9]⟩,
    ⟨.or, [19, 10]⟩, ⟨.and, [0, 15]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [2, 18]⟩,
    ⟨.and, [3, 14]⟩, ⟨.and, [4, 20]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [21, 22]⟩,
    ⟨.or, [23, 24]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [27, 28]⟩, ⟨.or, [30, 29]⟩], 31⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem earlier : NestedCover.ReadsBack 12 witness := by
  have h : ∀ j : Fin witness.gates.length,
      ((NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 12+j.val))) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j,hj⟩) i hi)

end PEqualNP.Outside.L_meta_79988

theorem PEqualNP.Outside.L_meta_79988 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22986805655 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_79988.witness, PEqualNP.Outside.L_meta_79988.mono,
    PEqualNP.Outside.L_meta_79988.earlier, by decide, ?_⟩
  unfold PEqualNP.Represents.Represents
  decide +kernel
