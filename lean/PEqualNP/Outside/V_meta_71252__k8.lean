import PEqualNP.Outside.L_meta_12419

namespace PEqualNP.Outside.V_meta_71252__k8_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 5 → Bool) := (3941132424 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[
  ⟨.or, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 7]⟩,
  ⟨.and, [0, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem upper : HasCircuitSize 5 target 8 :=
  ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 5 target t) : 8 ≤ t := by
  apply PEqualNP.Outside.L_meta_12419.base t
  have indices : ∀ x : Fin 5 → Bool, tableIndex x =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) := by decide +kernel
  obtain ⟨C, fan, size, ok⟩ := h
  refine ⟨C, fan, size, fun x => ?_⟩
  simpa only [target, indices] using ok x

end PEqualNP.Outside.V_meta_71252__k8_aux

theorem PEqualNP.Outside.V_meta_71252__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (3941132424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (3941132424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_71252__k8_aux.upper, PEqualNP.Outside.V_meta_71252__k8_aux.lower⟩
