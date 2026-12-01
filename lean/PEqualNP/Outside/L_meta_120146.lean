import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120146_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩

theorem fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem earlier : NestedCover.ReadsBack 10 witness := by
  have h : ∀ j : Fin witness.gates.length,
      ((NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 10+j.val))) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j,hj⟩) i hi)

end PEqualNP.Outside.L_meta_120146_aux

theorem PEqualNP.Outside.L_meta_120146 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19445158 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120146_aux.witness, PEqualNP.Outside.L_meta_120146_aux.fan, PEqualNP.Outside.L_meta_120146_aux.earlier, by decide, ?_⟩
  unfold PEqualNP.Represents.Represents
  decide +kernel
