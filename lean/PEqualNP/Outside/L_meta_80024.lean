import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80024
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [7, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [14, 9]⟩,
    ⟨.or, [15, 8]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [18, 9]⟩,
    ⟨.or, [18, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 19]⟩, ⟨.and, [2, 15]⟩,
    ⟨.and, [3, 16]⟩, ⟨.and, [4, 17]⟩, ⟨.and, [5, 20]⟩, ⟨.or, [21, 22]⟩,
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

end PEqualNP.Outside.L_meta_80024

theorem PEqualNP.Outside.L_meta_80024 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58111465362 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80024.witness, PEqualNP.Outside.L_meta_80024.mono,
    PEqualNP.Outside.L_meta_80024.earlier, by decide, ?_⟩
  unfold PEqualNP.Represents.Represents
  decide +kernel
