import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71140
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [14, 3]⟩,
    ⟨.or, [8, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [0, 2]⟩,
    ⟨.and, [19, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [4, 21]⟩, ⟨.or, [10, 11]⟩,
    ⟨.and, [1, 23]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [25, 26]⟩,
    ⟨.or, [27, 24]⟩], 28⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem earlier : NestedCover.ReadsBack 12 witness := by
  have h : ∀ j : Fin witness.gates.length,
      ((NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 12+j.val))) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j,hj⟩) i hi)

end PEqualNP.Outside.L_meta_71140

theorem PEqualNP.Outside.L_meta_71140 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22772022294 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_71140.witness, PEqualNP.Outside.L_meta_71140.mono,
    PEqualNP.Outside.L_meta_71140.earlier, by decide, ?_⟩
  unfold PEqualNP.Represents.Represents
  decide +kernel
